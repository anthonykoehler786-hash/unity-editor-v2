using System;
using System.Collections.Generic;
using System.Drawing;
using System.Drawing.Drawing2D;
using System.Drawing.Imaging;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using System.Text;
using System.Windows.Forms;

// ---------- leitor binario ----------
class R {
    public byte[] b; public int p; public bool be;
    public R(byte[] b, bool be, int p = 0) { this.b = b; this.be = be; this.p = p; }
    public uint U32() { uint v = be ? (uint)(b[p] << 24 | b[p + 1] << 16 | b[p + 2] << 8 | b[p + 3]) : BitConverter.ToUInt32(b, p); p += 4; return v; }
    public int I32() { return (int)U32(); }
    public long I64() { long a = U32(), c = U32(); return be ? (a << 32) | c : (c << 32) | a; }
    public ushort U16() { ushort v = be ? (ushort)(b[p] << 8 | b[p + 1]) : BitConverter.ToUInt16(b, p); p += 2; return v; }
    public string Str() { int s = p; while (b[p] != 0) p++; var t = Encoding.UTF8.GetString(b, s, p - s); p++; return t; }
    public void Align(int a) { p = (p + a - 1) / a * a; }
    public string Str32() { int n = I32(); if (n < 0 || n > b.Length - p) throw new Exception("string"); var t = Encoding.UTF8.GetString(b, p, n); p += n; Align(4); return t; }
}

// ---------- descompressao ----------
static class Lz4 {
    public static byte[] Dec(byte[] s, int o, int n, int outSize) {
        var d = new byte[outSize]; int ip = o, end = o + n, op = 0;
        while (ip < end) {
            int t = s[ip++]; int lit = t >> 4;
            if (lit == 15) { int x; do { x = s[ip++]; lit += x; } while (x == 255); }
            Buffer.BlockCopy(s, ip, d, op, lit); ip += lit; op += lit;
            if (ip >= end) break;
            int off = s[ip] | (s[ip + 1] << 8); ip += 2;
            int ml = t & 15;
            if (ml == 15) { int x; do { x = s[ip++]; ml += x; } while (x == 255); }
            ml += 4; int cp = op - off;
            for (int i = 0; i < ml; i++) d[op++] = d[cp++];
        }
        return d;
    }
}

static class Lzma {
    class Rc {
        byte[] b; int p; uint rg = 0xFFFFFFFF, cd;
        public Rc(byte[] b, int p) { this.b = b; this.p = p + 1; for (int i = 0; i < 4; i++) cd = (cd << 8) | b[this.p++]; }
        void N() { if (rg < (1u << 24)) { rg <<= 8; cd = (cd << 8) | b[p++]; } }
        public uint Bit(ushort[] pr, int i) {
            uint bd = (rg >> 11) * pr[i]; uint r;
            if (cd < bd) { rg = bd; pr[i] += (ushort)((2048 - pr[i]) >> 5); r = 0; }
            else { rg -= bd; cd -= bd; pr[i] -= (ushort)(pr[i] >> 5); r = 1; }
            N(); return r;
        }
        public uint Dir(int n) {
            uint r = 0;
            while (n-- > 0) { rg >>= 1; cd -= rg; uint t = (cd >> 31) == 0 ? 0u : 0xFFFFFFFFu; cd += rg & t; N(); r = (r << 1) + t + 1; }
            return r;
        }
        public uint Tree(ushort[] pr, int o, int n) { uint m = 1; for (int i = 0; i < n; i++) m = (m << 1) + Bit(pr, o + (int)m); return m - (1u << n); }
        public uint RTree(ushort[] pr, int o, int n) { uint m = 1, s = 0; for (int i = 0; i < n; i++) { uint x = Bit(pr, o + (int)m); m = (m << 1) + x; s |= x << i; } return s; }
    }
    class Ln {
        public ushort[] ch = Init(2), lo = Init(128), mi = Init(128), hi = Init(256);
        public uint Dec(Rc rc, int ps) {
            if (rc.Bit(ch, 0) == 0) return rc.Tree(lo, ps << 3, 3);
            if (rc.Bit(ch, 1) == 0) return 8 + rc.Tree(mi, ps << 3, 3);
            return 16 + rc.Tree(hi, 0, 8);
        }
    }
    static ushort[] Init(int n) { var a = new ushort[n]; for (int i = 0; i < n; i++) a[i] = 1024; return a; }
    public static byte[] Dec(byte[] s, int o, int outSize) {
        int d = s[o]; int lc = d % 9; d /= 9; int lp = d % 5; int pb = d / 5;
        var rc = new Rc(s, o + 5); var res = new byte[outSize];
        var lit = Init(0x300 << (lc + lp)); var im = Init(192); var ir = Init(12); var g0 = Init(12); var g1 = Init(12); var g2 = Init(12); var r0l = Init(192);
        var ps = new ushort[4][]; for (int i = 0; i < 4; i++) ps[i] = Init(64);
        var pd = Init(115); var al = Init(16); var ln = new Ln(); var rl = new Ln();
        int st = 0; uint r0 = 0, r1 = 0, r2 = 0, r3 = 0; int op = 0;
        while (op < outSize) {
            int pos = op & ((1 << pb) - 1);
            if (rc.Bit(im, (st << 4) + pos) == 0) {
                int pv = op > 0 ? res[op - 1] : 0;
                int off = 0x300 * (((op & ((1 << lp) - 1)) << lc) + (pv >> (8 - lc)));
                uint sy = 1;
                if (st >= 7) {
                    uint mb = res[op - (int)r0 - 1];
                    do { uint mbit = (mb >> 7) & 1; mb <<= 1; uint bit = rc.Bit(lit, off + (int)(((1 + mbit) << 8) + sy)); sy = (sy << 1) | bit; if (mbit != bit) break; } while (sy < 0x100);
                }
                while (sy < 0x100) sy = (sy << 1) | rc.Bit(lit, off + (int)sy);
                res[op++] = (byte)sy; st = st < 4 ? 0 : st < 10 ? st - 3 : st - 6; continue;
            }
            uint len;
            if (rc.Bit(ir, st) == 0) {
                r3 = r2; r2 = r1; r1 = r0; len = ln.Dec(rc, pos); st = st < 7 ? 7 : 10;
                int a = (int)(len < 4 ? len : 3); uint sl = rc.Tree(ps[a], 0, 6); uint dist;
                if (sl < 4) dist = sl;
                else {
                    int nd = (int)(sl >> 1) - 1; dist = (2 | (sl & 1)) << nd;
                    if (sl < 14) dist += rc.RTree(pd, (int)(dist - sl), nd);
                    else { dist += rc.Dir(nd - 4) << 4; dist += rc.RTree(al, 0, 4); }
                }
                r0 = dist; if (r0 == 0xFFFFFFFF) break;
            } else {
                if (rc.Bit(g0, st) == 0) {
                    if (rc.Bit(r0l, (st << 4) + pos) == 0) { st = st < 7 ? 9 : 11; res[op] = res[op - (int)r0 - 1]; op++; continue; }
                } else {
                    uint dd;
                    if (rc.Bit(g1, st) == 0) dd = r1; else { if (rc.Bit(g2, st) == 0) dd = r2; else { dd = r3; r3 = r2; } r2 = r1; }
                    r1 = r0; r0 = dd;
                }
                len = rl.Dec(rc, pos); st = st < 7 ? 8 : 11;
            }
            len += 2;
            for (uint i = 0; i < len && op < outSize; i++) { res[op] = res[op - (int)r0 - 1]; op++; }
        }
        return res;
    }
}

// ---------- arquivo serializado (.assets / CAB) ----------
class Obj { public long Id; public int Cls; public long Start; public uint Size; public int PS, PZ, TI; public string Name = ""; }
class Tex { public int W, H, F, DP, CIS; }

class SFile {
    public byte[] B; public List<Obj> Os = new List<Obj>(); public List<TT> Types = new List<TT>(); public long DO; public bool Be, Wide; public int PFS;
    static readonly HashSet<int> Named = new HashSet<int> { 21, 28, 43, 49, 74, 83, 115, 128, 213 };
    static readonly Dictionary<int, int> Bpp = new Dictionary<int, int> { { 1, 1 }, { 3, 3 }, { 4, 4 }, { 5, 4 }, { 14, 4 } };

    public static SFile Parse(byte[] b) { try { return P(b); } catch { return null; } }
    static SFile P(byte[] b) {
        var f = new SFile { B = b }; var r = new R(b, true);
        r.U32(); r.U32(); uint ver = r.U32(); long dof = r.U32();
        if (ver < 16 || ver > 30) return null;
        f.PFS = 4; byte en = b[16]; r.p = 20;
        if (ver >= 22) { r.U32(); f.PFS = r.p; r.I64(); dof = r.I64(); r.I64(); f.Wide = true; }
        f.DO = dof; f.Be = en != 0; r.be = f.Be;
        r.Str(); r.I32(); bool tt = b[r.p++] != 0;
        int tc = r.I32(); var cls = new List<int>();
        for (int i = 0; i < tc; i++) {
            int c = r.I32(); cls.Add(c); r.p += ver >= 17 ? 3 : 1;
            if (c == 114) r.p += 16;
            r.p += 16;
            var tp = new TT { Cls = c }; f.Types.Add(tp);
            if (tt) {
                int nc = r.I32(), sb = r.I32(); int sz = ver >= 19 ? 32 : 24; int ns = r.p;
                try { tp.Root = TN.Build(b, f.Be, ns, nc, sz, ns + nc * sz, sb); } catch { }
                r.p += nc * sz + sb; if (ver >= 21) { int d = r.I32(); r.p += d * 4; }
            }
        }
        int oc = r.I32();
        for (int i = 0; i < oc; i++) {
            r.Align(4); var o = new Obj(); o.Id = r.I64(); o.PS = r.p;
            o.Start = f.Wide ? r.I64() : r.U32(); o.PZ = r.p; o.Size = r.U32();
            int t = r.I32(); if (ver < 17) r.p += 3; o.TI = t; o.Cls = t >= 0 && t < cls.Count ? cls[t] : -1; f.Os.Add(o);
        }
        foreach (var o in f.Os) o.Name = f.NameOf(o);
        if (f.Os.Count == 0) return null;
        return f;
    }
    string NameOf(Obj o) {
        if (!Named.Contains(o.Cls)) return "";
        try { var r = new R(B, Be, (int)(DO + o.Start)); int n = r.I32(); if (n < 0 || n > 256 || n > o.Size) return ""; return Encoding.UTF8.GetString(B, r.p, n); } catch { return ""; }
    }
    void Put(int pos, ulong v, int n, bool be) {
        for (int i = 0; i < n; i++) B[pos + (be ? n - 1 - i : i)] = (byte)(v >> (8 * i));
    }
    public void Replace(Obj o, byte[] nb) {
        if (nb.Length <= o.Size) Array.Copy(nb, 0, B, DO + o.Start, nb.Length);
        else {
            int pos = (B.Length + 15) / 16 * 16; var n = new byte[pos + nb.Length];
            Array.Copy(B, n, B.Length); Array.Copy(nb, 0, n, pos, nb.Length); B = n;
            o.Start = pos - DO; Put(o.PS, (ulong)o.Start, Wide ? 8 : 4, Be);
        }
        o.Size = (uint)nb.Length; Put(o.PZ, o.Size, 4, Be);
        Put(PFS, (ulong)B.Length, Wide ? 8 : 4, true);
    }
    public byte[] Raw(Obj o) { var r = new byte[o.Size]; Array.Copy(B, DO + o.Start, r, 0, r.Length); return r; }

    // Texture2D (Unity 2017.3+, formatos RGBA32/RGB24/ARGB32/BGRA32/Alpha8)
    public Tex ReadTex(Obj o) {
        int bs = (int)(DO + o.Start); var r0 = new R(B, Be, bs); int n = r0.I32(); if (n < 0 || n > 256) return null;
        int np = bs + 4 + ((n + 3) & ~3);
        for (int opt = 0; opt < 2; opt++) for (int st = 0; st < 2; st++) {
            try {
                var r = new R(B, Be, np + 5 + opt); r.Align(4);
                int w = r.I32(), h = r.I32(), c = r.I32(); if (st == 1) r.I32(); int fm = r.I32(); int bp;
                if (w <= 0 || h <= 0 || w > 16384 || h > 16384 || !Bpp.TryGetValue(fm, out bp) || c < w * h * bp || c > w * h * bp * 2) continue;
                int e = Math.Min(r.p + 48, B.Length - 4);
                for (int i = r.p; i < e; i++) { var q = new R(B, Be, i); if (q.I32() == c && i + 4 + c <= B.Length) return new Tex { W = w, H = h, F = fm, DP = i + 4, CIS = c }; }
            } catch { }
        }
        return null;
    }
    public Bitmap ToBmp(Tex t) {
        int bp = Bpp[t.F]; var px = new byte[t.W * t.H * 4];
        for (int y = 0; y < t.H; y++) for (int x = 0; x < t.W; x++) {
            int s = t.DP + ((t.H - 1 - y) * t.W + x) * bp, d = (y * t.W + x) * 4; byte r_ = 0, g_ = 0, b_ = 0, a_ = 255;
            switch (t.F) {
                case 1: r_ = g_ = b_ = B[s]; break;
                case 3: r_ = B[s]; g_ = B[s + 1]; b_ = B[s + 2]; break;
                case 4: r_ = B[s]; g_ = B[s + 1]; b_ = B[s + 2]; a_ = B[s + 3]; break;
                case 5: a_ = B[s]; r_ = B[s + 1]; g_ = B[s + 2]; b_ = B[s + 3]; break;
                case 14: b_ = B[s]; g_ = B[s + 1]; r_ = B[s + 2]; a_ = B[s + 3]; break;
            }
            px[d] = b_; px[d + 1] = g_; px[d + 2] = r_; px[d + 3] = a_;
        }
        var bm = new Bitmap(t.W, t.H, PixelFormat.Format32bppArgb);
        var bd = bm.LockBits(new Rectangle(0, 0, t.W, t.H), ImageLockMode.WriteOnly, PixelFormat.Format32bppArgb);
        Marshal.Copy(px, 0, bd.Scan0, px.Length); bm.UnlockBits(bd); return bm;
    }
    public void SetTex(Tex t, Bitmap src) {
        using (var bm = new Bitmap(t.W, t.H, PixelFormat.Format32bppArgb)) {
            using (var g = Graphics.FromImage(bm)) { g.InterpolationMode = InterpolationMode.HighQualityBicubic; g.Clear(Color.Transparent); g.DrawImage(src, 0, 0, t.W, t.H); }
            var bd = bm.LockBits(new Rectangle(0, 0, t.W, t.H), ImageLockMode.ReadOnly, PixelFormat.Format32bppArgb);
            var px = new byte[t.W * t.H * 4]; Marshal.Copy(bd.Scan0, px, 0, px.Length); bm.UnlockBits(bd);
            int bp = Bpp[t.F];
            for (int y = 0; y < t.H; y++) for (int x = 0; x < t.W; x++) {
                int s = (y * t.W + x) * 4, d = t.DP + ((t.H - 1 - y) * t.W + x) * bp; byte b_ = px[s], g_ = px[s + 1], r_ = px[s + 2], a_ = px[s + 3];
                switch (t.F) {
                    case 1: B[d] = a_; break;
                    case 3: B[d] = r_; B[d + 1] = g_; B[d + 2] = b_; break;
                    case 4: B[d] = r_; B[d + 1] = g_; B[d + 2] = b_; B[d + 3] = a_; break;
                    case 5: B[d] = a_; B[d + 1] = r_; B[d + 2] = g_; B[d + 3] = b_; break;
                    case 14: B[d] = b_; B[d + 1] = g_; B[d + 2] = r_; B[d + 3] = a_; break;
                }
            }
        }
    }
}

// ---------- documento (.unity3d ou .assets) ----------
class Node { public string Path; public uint Fl; public byte[] Data; public SFile SF; public byte[] Bytes { get { return SF != null ? SF.B : Data; } } }
class Doc {
    public string File; public bool Bundle; public uint Ver; public string UV = "", Rev = ""; public List<Node> Ns = new List<Node>();

    static byte[] Unc(byte[] b, int p, int c, int u, int t) {
        if (t == 0) { var r = new byte[u]; Array.Copy(b, p, r, 0, u); return r; }
        if (t == 1) return Lzma.Dec(b, p, u);
        return Lz4.Dec(b, p, c, u);
    }
    public static Doc Load(string path) {
        var b = System.IO.File.ReadAllBytes(path); var d = new Doc { File = path };
        if (b.Length > 8 && Encoding.ASCII.GetString(b, 0, 7) == "UnityFS") {
            d.Bundle = true; var r = new R(b, true); r.Str();
            d.Ver = r.U32(); d.UV = r.Str(); d.Rev = r.Str(); r.I64();
            uint cs = r.U32(), us = r.U32(), fl = r.U32();
            if (d.Ver >= 7) r.Align(16);
            int bstart = (fl & 0x80) != 0 ? b.Length - (int)cs : r.p;
            var bi = Unc(b, bstart, (int)cs, (int)us, (int)(fl & 0x3F));
            int dstart = (fl & 0x80) != 0 ? r.p : bstart + (int)cs;
            if ((fl & 0x200) != 0) dstart = (dstart + 15) / 16 * 16;
            var q = new R(bi, true, 16); int bc = q.I32(); var bl = new List<uint[]>(); long total = 0;
            for (int i = 0; i < bc; i++) { uint u = q.U32(), c = q.U32(), f = q.U16(); bl.Add(new[] { u, c, f }); total += u; }
            var all = new byte[total]; int pos = dstart, op = 0;
            foreach (var x in bl) { var blk = Unc(b, pos, (int)x[1], (int)x[0], (int)(x[2] & 0x3F)); Array.Copy(blk, 0, all, op, blk.Length); op += blk.Length; pos += (int)x[1]; }
            int nc = q.I32();
            for (int i = 0; i < nc; i++) {
                long off = q.I64(), sz = q.I64(); uint f = q.U32(); string nm = q.Str(); var data = new byte[sz]; Array.Copy(all, off, data, 0, sz);
                d.Ns.Add(new Node { Path = nm, Fl = f, Data = data });
            }
        } else d.Ns.Add(new Node { Path = System.IO.Path.GetFileName(path), Data = b });
        foreach (var n in d.Ns) n.SF = SFile.Parse(n.Data);
        return d;
    }
    static void W32(Stream s, uint v) { s.WriteByte((byte)(v >> 24)); s.WriteByte((byte)(v >> 16)); s.WriteByte((byte)(v >> 8)); s.WriteByte((byte)v); }
    static void W64(Stream s, long v) { W32(s, (uint)(v >> 32)); W32(s, (uint)v); }
    static void WZ(Stream s, string t) { var a = Encoding.UTF8.GetBytes(t); s.Write(a, 0, a.Length); s.WriteByte(0); }
    public byte[] Pack() {
        if (!Bundle) return Ns[0].Bytes;
        var data = new MemoryStream(); var bi = new MemoryStream(); var offs = new List<long>();
        foreach (var n in Ns) { offs.Add(data.Length); var x = n.Bytes; data.Write(x, 0, x.Length); }
        bi.Write(new byte[16], 0, 16); W32(bi, 1); W32(bi, (uint)data.Length); W32(bi, (uint)data.Length); bi.WriteByte(0); bi.WriteByte(0);
        W32(bi, (uint)Ns.Count);
        for (int i = 0; i < Ns.Count; i++) { W64(bi, offs[i]); W64(bi, Ns[i].Bytes.Length); W32(bi, Ns[i].Fl); WZ(bi, Ns[i].Path); }
        var o = new MemoryStream(); WZ(o, "UnityFS"); W32(o, Ver); WZ(o, UV); WZ(o, Rev);
        long sp = o.Position; W64(o, 0); W32(o, (uint)bi.Length); W32(o, (uint)bi.Length); W32(o, 0x40);
        if (Ver >= 7) while (o.Position % 16 != 0) o.WriteByte(0);
        bi.WriteTo(o); data.WriteTo(o);
        var a = o.ToArray(); long L = a.Length; for (int i = 0; i < 8; i++) a[sp + i] = (byte)(L >> (8 * (7 - i)));
        return a;
    }
}

// ---------- interface ----------
class MainForm : Form {
    Doc doc; TreeView tv = new TreeView(); PictureBox pb = new PictureBox(); TextBox tb = new TextBox(); Label lbl = new Label();

    public MainForm() {
        Text = "Unity Editor"; Width = 1000; Height = 640; Font = new Font("Segoe UI", 11);
        var top = new FlowLayoutPanel { Dock = DockStyle.Top, Height = 48 };
        Btn(top, "Abrir", Open); Btn(top, "Salvar como", Save); Btn(top, "Exportar", Exp); Btn(top, "Substituir", Rep);
        var sp = new SplitContainer { Dock = DockStyle.Fill, SplitterDistance = 380 };
        tv.Dock = DockStyle.Fill; sp.Panel1.Controls.Add(tv);
        pb.Dock = DockStyle.Fill; pb.SizeMode = PictureBoxSizeMode.Zoom; pb.Visible = false;
        tb.Dock = DockStyle.Fill; tb.Multiline = true; tb.ReadOnly = true; tb.ScrollBars = ScrollBars.Both; tb.WordWrap = false; tb.Font = new Font("Consolas", 10); tb.Visible = false;
        lbl.Dock = DockStyle.Fill; lbl.TextAlign = ContentAlignment.MiddleCenter; lbl.Text = "Prévia indisponível";
        sp.Panel2.Controls.Add(pb); sp.Panel2.Controls.Add(tb); sp.Panel2.Controls.Add(lbl);
        Controls.Add(sp); Controls.Add(top);
        tv.AfterSelect += (s, e) => Preview();
    }
    void Btn(Control c, string t, Action a) { var b = new Button { Text = t, AutoSize = true, Height = 40 }; b.Click += (s, e) => a(); c.Controls.Add(b); }

    static string CN(int c) {
        switch (c) {
            case 1: return "GameObject"; case 21: return "Material"; case 28: return "Texture2D"; case 43: return "Mesh"; case 48: return "Shader";
            case 49: return "TextAsset"; case 74: return "AnimationClip"; case 83: return "AudioClip"; case 114: return "MonoBehaviour";
            case 115: return "MonoScript"; case 128: return "Font"; case 213: return "Sprite"; default: return "Classe " + c;
        }
    }
    void Fill() {
        tv.BeginUpdate(); tv.Nodes.Clear();
        var root = tv.Nodes.Add(System.IO.Path.GetFileName(doc.File));
        foreach (var n in doc.Ns) {
            var tn = root.Nodes.Add(n.Path + "  (" + n.Bytes.Length + " B)"); tn.Tag = n;
            if (n.SF != null) foreach (var o in n.SF.Os) { var on = tn.Nodes.Add(CN(o.Cls) + ": " + (o.Name != "" ? o.Name : o.Id.ToString())); on.Tag = new Tuple<Node, Obj>(n, o); }
        }
        root.Expand(); tv.EndUpdate(); Preview();
    }
    void Open() {
        var d = new OpenFileDialog { Filter = "Unity|*.unity3d;*.assets;*.bundle;*.*" };
        if (d.ShowDialog() != DialogResult.OK) return;
        try { doc = Doc.Load(d.FileName); Ed.Cur = doc; Fill(); } catch (Exception e) { MessageBox.Show("Não foi possível abrir: " + e.Message); }
    }
    void Save() {
        if (doc == null) return;
        var d = new SaveFileDialog { FileName = System.IO.Path.GetFileName(doc.File) };
        if (d.ShowDialog() != DialogResult.OK) return;
        try { File.WriteAllBytes(d.FileName, doc.Pack()); MessageBox.Show("Salvo."); } catch (Exception e) { MessageBox.Show(e.Message); }
    }
    static bool IsImg(byte[] b) { return b.Length > 4 && ((b[0] == 0x89 && b[1] == 0x50) || (b[0] == 0xFF && b[1] == 0xD8)); }
    static bool IsText(byte[] b) { return b.Length > 0 && b.Take(512).All(c => c >= 9); }
    static string Crlf(string s) { return s.Replace("\r\n", "\n").Replace("\n", "\r\n"); }
    void ShowPb(Image i) { pb.Image = i; pb.Visible = true; tb.Visible = false; lbl.Visible = false; }
    void ShowTb(string s) { tb.Text = Crlf(s); tb.Visible = true; pb.Visible = false; lbl.Visible = false; }

    void Preview() {
        pb.Visible = tb.Visible = false; lbl.Visible = true;
        var t = tv.SelectedNode == null ? null : tv.SelectedNode.Tag;
        try {
            if (t is Node) {
                var b = ((Node)t).Bytes;
                if (IsImg(b)) ShowPb(Image.FromStream(new MemoryStream(b)));
                else if (IsText(b)) ShowTb(Encoding.UTF8.GetString(b, 0, Math.Min(b.Length, 100000)));
            } else if (t is Tuple<Node, Obj>) {
                var x = (Tuple<Node, Obj>)t; var f = x.Item1.SF; var o = x.Item2;
                var r = new R(f.B, f.Be, (int)(f.DO + o.Start));
                var im = Ed.Preview(f, o); if (im != null) { ShowPb(im); return; }
                var inf = Ed.Info(f, o); if (inf != null) { ShowTb(inf); return; }
                if (o.Cls == 28) { var tx = f.ReadTex(o); if (tx != null) ShowPb(f.ToBmp(tx)); }
                else if (o.Cls == 49) { r.Str32(); int n = r.I32(); ShowTb(Encoding.UTF8.GetString(f.B, r.p, n)); }
                else if (o.Cls == 115) { r.Str32(); r.I32(); r.p += 16; string c = r.Str32(), ns = r.Str32(), asm = r.Str32(); ShowTb("Classe: " + c + "\nNamespace: " + ns + "\nAssembly: " + asm); }
            }
        } catch { pb.Visible = tb.Visible = false; lbl.Visible = true; }
    }
    static string Safe(string n) { foreach (var c in Path.GetInvalidFileNameChars()) n = n.Replace(c, '_'); return n; }
    void Exp() {
        var t = tv.SelectedNode == null ? null : tv.SelectedNode.Tag; if (t == null) return;
        var sd = new SaveFileDialog();
        try {
            if (t is Node) { var n = (Node)t; sd.FileName = Safe(n.Path); if (sd.ShowDialog() == DialogResult.OK) File.WriteAllBytes(sd.FileName, n.Bytes); return; }
            var x = (Tuple<Node, Obj>)t; var f = x.Item1.SF; var o = x.Item2; string nm = Safe(o.Name != "" ? o.Name : o.Id.ToString());
            var tx = o.Cls == 28 ? f.ReadTex(o) : null;
            sd.FileName = nm + (tx != null ? ".png" : ".bin"); if (sd.ShowDialog() != DialogResult.OK) return;
            if (tx != null) using (var bm = f.ToBmp(tx)) bm.Save(sd.FileName, ImageFormat.Png); else File.WriteAllBytes(sd.FileName, f.Raw(o));
        } catch (Exception e) { MessageBox.Show(e.Message); }
    }
    static void WS(MemoryStream m, byte[] s, bool be) {
        var l = BitConverter.GetBytes(s.Length); if (be) Array.Reverse(l);
        m.Write(l, 0, 4); m.Write(s, 0, s.Length); while (m.Length % 4 != 0) m.WriteByte(0);
    }
    void Rep() {
        var t = tv.SelectedNode == null ? null : tv.SelectedNode.Tag;
        if (t == null) { MessageBox.Show("Selecione um item para substituir."); return; }
        var od = new OpenFileDialog(); if (od.ShowDialog() != DialogResult.OK) return;
        try {
            if (t is Node) { var n = (Node)t; n.Data = File.ReadAllBytes(od.FileName); n.SF = SFile.Parse(n.Data); Fill(); return; }
            var x = (Tuple<Node, Obj>)t; var f = x.Item1.SF; var o = x.Item2;
            string er = Ed.Replace(f, o, od.FileName);
            if (er == "") { Preview(); return; }
            if (er != null) { MessageBox.Show(er); return; }
            if (o.Cls == 28) { var tx = f.ReadTex(o); if (tx != null) { using (var bm = new Bitmap(od.FileName)) f.SetTex(tx, bm); Preview(); return; } }
            if (o.Cls == 49) {
                var ms = new MemoryStream(); WS(ms, Encoding.UTF8.GetBytes(o.Name), f.Be); WS(ms, File.ReadAllBytes(od.FileName), f.Be);
                f.Replace(o, ms.ToArray()); Preview(); return;
            }
            f.Replace(o, File.ReadAllBytes(od.FileName)); Preview();
        } catch (Exception e) { MessageBox.Show(e.Message); }
    }
}

static class Program {
    [STAThread] static void Main() { Application.EnableVisualStyles(); Application.Run(new MainForm()); }
}
