using System;
using System.Collections.Generic;
using System.Drawing;
using System.Drawing.Drawing2D;
using System.Drawing.Imaging;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using System.Text;

// ---------- TypeTree ----------
class TT { public int Cls; public TN Root; }
class TN {
    public string Type, Name; public int Meta; public List<TN> Kids = new List<TN>();
    public bool Align { get { return (Meta & 0x4000) != 0; } }
    static readonly string CS = string.Join("\0", new[] {
        "AABB","AnimationClip","AnimationCurve","AnimationState","Array","Base","BitField","bitset","bool","char","ColorRGBA","Component","data","deque","double","dynamic_array",
        "FastPropertyName","first","float","Font","GameObject","Generic Mono","GradientNEW","GUID","GUIStyle","int","list","long long","map","Matrix4x4f","MdFour","MonoBehaviour",
        "MonoScript","m_ByteSize","m_Curve","m_EditorClassIdentifier","m_EditorHideFlags","m_Enabled","m_ExtensionPtr","m_GameObject","m_Index","m_IsArray","m_IsStatic","m_MetaFlag",
        "m_Name","m_ObjectHideFlags","m_PrefabInternal","m_PrefabParentObject","m_Script","m_StaticEditorFlags","m_Type","m_Version","Object","pair","PPtr<Component>","PPtr<GameObject>",
        "PPtr<Material>","PPtr<MonoBehaviour>","PPtr<MonoScript>","PPtr<Object>","PPtr<Prefab>","PPtr<Sprite>","PPtr<TextAsset>","PPtr<Texture>","PPtr<Texture2D>","PPtr<Transform>",
        "Prefab","Quaternionf","Rectf","RectInt","RectOffset","second","set","short","size","SInt16","SInt32","SInt64","SInt8","staticvector","string","TextAsset","TextMesh","Texture",
        "Texture2D","Transform","TypelessData","UInt16","UInt32","UInt64","UInt8","unsigned int","unsigned long long","unsigned short","vector","Vector2f","Vector3f","Vector4f",
        "m_ScriptingClassIdentifier","Gradient","Type*","int2_storage","int3_storage","BoundsInt","m_CorrespondingSourceObject","m_PrefabInstance","m_PrefabAsset","FileSize","Hash128" }) + "\0";
    static string S(byte[] b, int sb, uint off) {
        string src; int o;
        if ((off & 0x80000000) != 0) { o = (int)(off & 0x7FFFFFFF); int e = CS.IndexOf('\0', o); return CS.Substring(o, e - o); }
        o = sb + (int)off; int x = o; while (b[x] != 0) x++; return Encoding.UTF8.GetString(b, o, x - o);
    }
    public static TN Build(byte[] b, bool be, int ns, int nc, int sz, int sb, int sl) {
        var r = new R(b, be); var path = new List<TN>(); TN root = null;
        for (int i = 0; i < nc; i++) {
            r.p = ns + i * sz; r.U16(); int lv = b[r.p++]; r.p++; uint to = r.U32(), no = r.U32(); r.I32(); r.I32(); int meta = r.I32();
            var n = new TN { Type = S(b, sb, to), Name = S(b, sb, no), Meta = meta };
            while (path.Count > lv) path.RemoveAt(path.Count - 1);
            if (lv == 0) root = n; else path[lv - 1].Kids.Add(n);
            path.Add(n);
        }
        return root;
    }
}

class V {
    public TN N; public object Val; public List<V> Kids; public byte[] Raw;
    public V this[string k] { get { if (Kids != null) foreach (var c in Kids) if (c.N.Name == k) return c; return null; } }
    public V Path(string p) { V v = this; foreach (var s in p.Split('.')) { if (v == null) return null; v = v[s]; } return v; }
    public V A { get { if (N.Type == "Array") return this; return Kids != null && Kids.Count == 1 && Kids[0].N.Type == "Array" ? Kids[0] : null; } }
    public void Set(object o) { if (Val != null) Val = Convert.ChangeType(o, Val.GetType(), CultureInfo.InvariantCulture); }
    public long L() { return Convert.ToInt64(Val, CultureInfo.InvariantCulture); }
    public float F() { return Convert.ToSingle(Val, CultureInfo.InvariantCulture); }
    static bool IsByte(TN n) { return n.Type == "UInt8" || n.Type == "SInt8" || n.Type == "char"; }

    public static V Rd(TN n, R r) {
        var v = new V { N = n };
        switch (n.Type) {
            case "SInt8": v.Val = (sbyte)r.b[r.p++]; break;
            case "UInt8": case "char": v.Val = r.b[r.p++]; break;
            case "bool": v.Val = r.b[r.p++] != 0; break;
            case "SInt16": case "short": v.Val = (short)r.U16(); break;
            case "UInt16": case "unsigned short": v.Val = r.U16(); break;
            case "SInt32": case "int": v.Val = r.I32(); break;
            case "UInt32": case "unsigned int": case "Type*": v.Val = r.U32(); break;
            case "SInt64": case "long long": v.Val = r.I64(); break;
            case "UInt64": case "unsigned long long": case "FileSize": v.Val = (ulong)r.I64(); break;
            case "float": v.Val = BitConverter.ToSingle(BitConverter.GetBytes(r.U32()), 0); break;
            case "double": v.Val = BitConverter.Int64BitsToDouble(r.I64()); break;
            case "string": { int l = r.I32(); v.Val = Encoding.UTF8.GetString(r.b, r.p, l); r.p += l; r.Align(4); break; }
            case "TypelessData": { int l = r.I32(); v.Raw = new byte[l]; Array.Copy(r.b, r.p, v.Raw, 0, l); r.p += l; break; }
            case "Array": {
                int c = r.I32(); var el = n.Kids[1]; v.Kids = new List<V>();
                if (IsByte(el)) { v.Raw = new byte[c]; Array.Copy(r.b, r.p, v.Raw, 0, c); r.p += c; }
                else for (int i = 0; i < c; i++) v.Kids.Add(Rd(el, r));
                break;
            }
            default: v.Kids = new List<V>(); foreach (var k in n.Kids) v.Kids.Add(Rd(k, r)); break;
        }
        if (n.Align) r.Align(4);
        return v;
    }
    static void W(MemoryStream m, ulong v, int n, bool be) { for (int i = 0; i < n; i++) m.WriteByte((byte)(v >> (8 * (be ? n - 1 - i : i)))); }
    static void Pad(MemoryStream m) { while (m.Length % 4 != 0) m.WriteByte(0); }
    public static void Wr(V v, MemoryStream m, bool be) {
        var n = v.N;
        switch (n.Type) {
            case "SInt8": m.WriteByte((byte)(sbyte)v.Val); break;
            case "UInt8": case "char": m.WriteByte((byte)v.Val); break;
            case "bool": m.WriteByte((bool)v.Val ? (byte)1 : (byte)0); break;
            case "SInt16": case "short": W(m, (ushort)(short)v.Val, 2, be); break;
            case "UInt16": case "unsigned short": W(m, (ushort)v.Val, 2, be); break;
            case "SInt32": case "int": W(m, (uint)(int)v.Val, 4, be); break;
            case "UInt32": case "unsigned int": case "Type*": W(m, (uint)v.Val, 4, be); break;
            case "SInt64": case "long long": W(m, (ulong)(long)v.Val, 8, be); break;
            case "UInt64": case "unsigned long long": case "FileSize": W(m, (ulong)v.Val, 8, be); break;
            case "float": W(m, BitConverter.ToUInt32(BitConverter.GetBytes((float)v.Val), 0), 4, be); break;
            case "double": W(m, (ulong)BitConverter.DoubleToInt64Bits((double)v.Val), 8, be); break;
            case "string": { var b = Encoding.UTF8.GetBytes((string)v.Val); W(m, (uint)b.Length, 4, be); m.Write(b, 0, b.Length); Pad(m); break; }
            case "TypelessData": W(m, (uint)v.Raw.Length, 4, be); m.Write(v.Raw, 0, v.Raw.Length); break;
            case "Array":
                if (v.Raw != null) { W(m, (uint)v.Raw.Length, 4, be); m.Write(v.Raw, 0, v.Raw.Length); }
                else { W(m, (uint)v.Kids.Count, 4, be); foreach (var k in v.Kids) Wr(k, m, be); }
                break;
            default: foreach (var k in v.Kids) Wr(k, m, be); break;
        }
        if (n.Align) Pad(m);
    }
    public static V Zero(TN n) {
        var v = new V { N = n };
        switch (n.Type) {
            case "SInt8": v.Val = (sbyte)0; break;
            case "UInt8": case "char": v.Val = (byte)0; break;
            case "bool": v.Val = false; break;
            case "SInt16": case "short": v.Val = (short)0; break;
            case "UInt16": case "unsigned short": v.Val = (ushort)0; break;
            case "SInt32": case "int": v.Val = 0; break;
            case "UInt32": case "unsigned int": case "Type*": v.Val = 0u; break;
            case "SInt64": case "long long": v.Val = 0L; break;
            case "UInt64": case "unsigned long long": case "FileSize": v.Val = 0UL; break;
            case "float": v.Val = 0f; break;
            case "double": v.Val = 0d; break;
            case "string": v.Val = ""; break;
            case "TypelessData": v.Raw = new byte[0]; break;
            case "Array": v.Kids = new List<V>(); if (IsByte(n.Kids[1])) v.Raw = new byte[0]; break;
            default: v.Kids = n.Kids.Select(Zero).ToList(); break;
        }
        return v;
    }
    public void Reset() { var z = Zero(N); Val = z.Val; Kids = z.Kids; Raw = z.Raw; }
}

// ---------- edicao de objetos ----------
static class Ed {
    public static Doc Cur;
    static CultureInfo CI = CultureInfo.InvariantCulture;

    public static V Load(SFile f, Obj o) {
        try {
            if (o.TI < 0 || o.TI >= f.Types.Count) return null; var root = f.Types[o.TI].Root; if (root == null) return null;
            int st = (int)(f.DO + o.Start); var r = new R(f.B, f.Be, st); var v = V.Rd(root, r);
            return r.p - st <= o.Size ? v : null;
        } catch { return null; }
    }
    static void Save(SFile f, Obj o, V v) { var m = new MemoryStream(); V.Wr(v, m, f.Be); f.Replace(o, m.ToArray()); }
    static void SetF(V v, string path, object val) { var t = v.Path(path); if (t != null && t.Val != null) t.Set(val); }
    static Node ResNode(string path) {
        if (Cur == null || string.IsNullOrEmpty(path)) return null;
        string nm = path.Substring(path.LastIndexOf('/') + 1);
        return Cur.Ns.FirstOrDefault(n => n.Path == nm) ?? Cur.Ns.FirstOrDefault(n => n.Path.EndsWith(nm));
    }

    // ----- texturas -----
    static bool TexOf(V t, out int w, out int h, out int fm, out byte[] d) {
        w = (int)t["m_Width"].L(); h = (int)t["m_Height"].L(); fm = (int)t["m_TextureFormat"].L(); d = t["image data"].Raw;
        if (d == null || d.Length == 0) {
            d = null; var sd = t["m_StreamData"];
            if (sd != null) {
                var nd = ResNode((string)sd["path"].Val); long off = sd["offset"].L(), sz = sd["size"].L();
                if (nd != null && sz > 0 && off + sz <= nd.Data.Length) { d = new byte[sz]; Array.Copy(nd.Data, off, d, 0, sz); }
            }
        }
        return d != null;
    }
    static int[] C5(int c) { return new[] { ((c >> 11) & 31) * 255 / 31, ((c >> 5) & 63) * 255 / 63, (c & 31) * 255 / 31 }; }
    static void Dxt(byte[] d, byte[] px, int w, int h, bool a5) {
        int bw = (w + 3) / 4, bh = (h + 3) / 4, p = 0;
        for (int by = 0; by < bh; by++) for (int bx = 0; bx < bw; bx++) {
            var al = new int[16]; for (int i = 0; i < 16; i++) al[i] = 255;
            if (a5) {
                int a0 = d[p], a1 = d[p + 1]; var t = new int[8]; t[0] = a0; t[1] = a1;
                if (a0 > a1) for (int i = 1; i < 7; i++) t[i + 1] = ((7 - i) * a0 + i * a1) / 7;
                else { for (int i = 1; i < 5; i++) t[i + 1] = ((5 - i) * a0 + i * a1) / 5; t[6] = 0; t[7] = 255; }
                ulong bits = 0; for (int i = 0; i < 6; i++) bits |= (ulong)d[p + 2 + i] << (8 * i);
                for (int i = 0; i < 16; i++) al[i] = t[(int)((bits >> (3 * i)) & 7)];
                p += 8;
            }
            int c0 = d[p] | d[p + 1] << 8, c1 = d[p + 2] | d[p + 3] << 8; var C = new int[4][]; C[0] = C5(c0); C[1] = C5(c1); C[2] = new int[3]; C[3] = new int[3];
            bool op = a5 || c0 > c1;
            for (int k = 0; k < 3; k++) {
                if (op) { C[2][k] = (2 * C[0][k] + C[1][k]) / 3; C[3][k] = (C[0][k] + 2 * C[1][k]) / 3; }
                else { C[2][k] = (C[0][k] + C[1][k]) / 2; C[3][k] = 0; }
            }
            uint ix = BitConverter.ToUInt32(d, p + 4); p += 8;
            for (int i = 0; i < 16; i++) {
                int x = bx * 4 + (i & 3), y = by * 4 + (i >> 2); if (x >= w || y >= h) continue;
                int ci = (int)((ix >> (2 * i)) & 3), o = (y * w + x) * 4;
                px[o] = (byte)C[ci][0]; px[o + 1] = (byte)C[ci][1]; px[o + 2] = (byte)C[ci][2]; px[o + 3] = (byte)(!op && ci == 3 ? 0 : al[i]);
            }
        }
    }
    // RGBA com a linha 0 embaixo (ordem do Unity); null = formato sem suporte
    static byte[] Rgba(int w, int h, int fm, byte[] d) {
        int n = w * h; var p = new byte[n * 4];
        try {
            switch (fm) {
                case 1: for (int i = 0; i < n; i++) { p[i * 4] = p[i * 4 + 1] = p[i * 4 + 2] = d[i]; p[i * 4 + 3] = 255; } return p;
                case 3: for (int i = 0; i < n; i++) { p[i * 4] = d[i * 3]; p[i * 4 + 1] = d[i * 3 + 1]; p[i * 4 + 2] = d[i * 3 + 2]; p[i * 4 + 3] = 255; } return p;
                case 4: Array.Copy(d, p, n * 4); return p;
                case 5: for (int i = 0; i < n; i++) { p[i * 4 + 3] = d[i * 4]; p[i * 4] = d[i * 4 + 1]; p[i * 4 + 1] = d[i * 4 + 2]; p[i * 4 + 2] = d[i * 4 + 3]; } return p;
                case 14: for (int i = 0; i < n; i++) { p[i * 4 + 2] = d[i * 4]; p[i * 4 + 1] = d[i * 4 + 1]; p[i * 4] = d[i * 4 + 2]; p[i * 4 + 3] = d[i * 4 + 3]; } return p;
                case 10: Dxt(d, p, w, h, false); return p;
                case 12: Dxt(d, p, w, h, true); return p;
            }
        } catch { }
        return null;
    }
    static Bitmap Bmp(int w, int h, byte[] s) {
        var px = new byte[w * h * 4];
        for (int y = 0; y < h; y++) for (int x = 0; x < w; x++) {
            int a = ((h - 1 - y) * w + x) * 4, b = (y * w + x) * 4; px[b] = s[a + 2]; px[b + 1] = s[a + 1]; px[b + 2] = s[a]; px[b + 3] = s[a + 3];
        }
        var bm = new Bitmap(w, h, PixelFormat.Format32bppArgb);
        var bd = bm.LockBits(new Rectangle(0, 0, w, h), ImageLockMode.WriteOnly, PixelFormat.Format32bppArgb);
        Marshal.Copy(px, 0, bd.Scan0, px.Length); bm.UnlockBits(bd); return bm;
    }
    static byte[] FromBmp(Bitmap src, int w, int h) {
        using (var bm = new Bitmap(w, h, PixelFormat.Format32bppArgb)) {
            using (var g = Graphics.FromImage(bm)) { g.CompositingMode = CompositingMode.SourceCopy; g.InterpolationMode = InterpolationMode.HighQualityBicubic; g.DrawImage(src, 0, 0, w, h); }
            var bd = bm.LockBits(new Rectangle(0, 0, w, h), ImageLockMode.ReadOnly, PixelFormat.Format32bppArgb);
            var px = new byte[w * h * 4]; Marshal.Copy(bd.Scan0, px, 0, px.Length); bm.UnlockBits(bd);
            var o = new byte[px.Length];
            for (int y = 0; y < h; y++) for (int x = 0; x < w; x++) {
                int s = (y * w + x) * 4, d = ((h - 1 - y) * w + x) * 4; o[d] = px[s + 2]; o[d + 1] = px[s + 1]; o[d + 2] = px[s]; o[d + 3] = px[s + 3];
            }
            return o;
        }
    }
    static void PutTex(V t, int w, int h, byte[] rgba) {
        SetF(t, "m_Width", w); SetF(t, "m_Height", h); SetF(t, "m_TextureFormat", 4); SetF(t, "m_CompleteImageSize", w * h * 4); SetF(t, "m_MipCount", 1);
        t["image data"].Raw = rgba;
        var sd = t["m_StreamData"]; if (sd != null) { SetF(sd, "offset", 0); SetF(sd, "size", 0); SetF(sd, "path", ""); }
    }

    // ----- sprite -----
    static bool Sp(SFile f, V s, out Obj to, out V t, out int x, out int y, out int rw, out int rh) {
        to = null; t = null; x = y = rw = rh = 0;
        var rd = s["m_RD"]; var tp = rd["texture"]; if (tp["m_FileID"].L() != 0) return false;
        long id = tp["m_PathID"].L(); to = f.Os.FirstOrDefault(q => q.Id == id); if (to == null) return false;
        t = Load(f, to); if (t == null) return false;
        var tr = rd["textureRect"]; x = (int)Math.Round(tr["x"].F()); y = (int)Math.Round(tr["y"].F()); rw = (int)Math.Round(tr["width"].F()); rh = (int)Math.Round(tr["height"].F());
        return true;
    }

    public static Image Preview(SFile f, Obj o) {
        try {
            if (o.Cls != 28 && o.Cls != 213) return null;
            var v = Load(f, o); if (v == null) return null; int w, h, fm; byte[] d;
            if (o.Cls == 28) { if (!TexOf(v, out w, out h, out fm, out d)) return null; var p = Rgba(w, h, fm, d); return p == null ? null : Bmp(w, h, p); }
            Obj to; V t; int x, y, rw, rh;
            if (!Sp(f, v, out to, out t, out x, out y, out rw, out rh) || !TexOf(t, out w, out h, out fm, out d)) return null;
            var q = Rgba(w, h, fm, d); if (q == null) return null;
            using (var full = Bmp(w, h, q)) {
                int cy = Math.Max(0, h - y - rh), cx = Math.Max(0, x); int cw = Math.Min(rw, w - cx), ch = Math.Min(rh, h - cy);
                return full.Clone(new Rectangle(cx, cy, cw, ch), PixelFormat.Format32bppArgb);
            }
        } catch { return null; }
    }
    public static string Info(SFile f, Obj o) {
        try {
            if (o.Cls != 43 && o.Cls != 83 && o.Cls != 28) return null; var v = Load(f, o); if (v == null) return null;
            if (o.Cls == 43) return "Mesh: " + o.Name + "\nVértices: " + v.Path("m_VertexData.m_VertexCount").L() + "\nSubmeshes: " + v["m_SubMeshes"].A.Kids.Count + "\n\nPrévia 3D ainda indisponível.\nUse Substituir com um .obj.";
            if (o.Cls == 83) return "AudioClip: " + o.Name + "\nCanais: " + v["m_Channels"].L() + "\nFrequência: " + v["m_Frequency"].L() + " Hz\nDuração: " + v["m_Length"].F().ToString("0.00", CI) + " s\n\nUse Substituir com um .wav (PCM 16-bit).";
            int w, h, fm; byte[] d; if (TexOf(v, out w, out h, out fm, out d)) return "Texture2D " + w + "x" + h + "\nFormato Unity nº " + fm + " sem suporte na prévia.\nSubstituir funciona (vira RGBA32).";
            return null;
        } catch { return null; }
    }

    // ----- substituir: null = nao tratado, "" = ok, outro = erro -----
    public static string Replace(SFile f, Obj o, string file) {
        if (o.Cls != 28 && o.Cls != 213 && o.Cls != 43 && o.Cls != 83) return null;
        var v = Load(f, o); if (v == null) return o.TI >= 0 && o.TI < f.Types.Count && f.Types[o.TI].Root == null ? "Este arquivo não tem TypeTree (Unity removeu). Só dá para substituir os bytes brutos." : null;
        try {
            if (o.Cls == 28) { using (var bm = new Bitmap(file)) PutTex(v, bm.Width, bm.Height, FromBmp(bm, bm.Width, bm.Height)); Save(f, o, v); return ""; }
            if (o.Cls == 213) {
                Obj to; V t; int x, y, rw, rh, w, h, fm; byte[] d;
                if (!Sp(f, v, out to, out t, out x, out y, out rw, out rh)) return "Textura do Sprite não está neste arquivo.";
                if (!TexOf(t, out w, out h, out fm, out d)) return "Dados da textura indisponíveis (.resS ausente?).";
                var rg = Rgba(w, h, fm, d); if (rg == null) return "Formato de textura " + fm + " sem suporte. Substitua a Texture2D inteira.";
                using (var full = Bmp(w, h, rg)) using (var src = new Bitmap(file)) {
                    using (var g = Graphics.FromImage(full)) { g.CompositingMode = CompositingMode.SourceCopy; g.InterpolationMode = InterpolationMode.HighQualityBicubic; g.DrawImage(src, new Rectangle(x, h - y - rh, rw, rh)); }
                    PutTex(t, w, h, FromBmp(full, w, h));
                }
                Save(f, to, t); return "";
            }
            if (o.Cls == 43) { string e = MeshFromObj(v, file); if (e != "") return e; Save(f, o, v); return ""; }
            string ea = AudioFromWav(v, file); if (ea != "") return ea; Save(f, o, v); return "";
        } catch (Exception ex) { return "Falhou: " + ex.Message; }
    }

    // ----- mesh a partir de .obj -----
    static int Ix(string s, int n) { int i = int.Parse(s, CI); return i > 0 ? i - 1 : n + i; }
    static void SetCh(V c, int off, int dim) { SetF(c, "stream", 0); SetF(c, "offset", off); SetF(c, "format", 0); SetF(c, "dimension", dim); }
    static string MeshFromObj(V m, string file) {
        var P = new List<float[]>(); var N = new List<float[]>(); var T = new List<float[]>(); var vs = new List<float[]>(); var map = new Dictionary<string, int>(); var idx = new List<int>();
        foreach (var ln in File.ReadLines(file)) {
            var s = ln.Trim().Split(new[] { ' ', '\t' }, StringSplitOptions.RemoveEmptyEntries); if (s.Length < 2) continue;
            if (s[0] == "v") P.Add(new[] { float.Parse(s[1], CI), float.Parse(s[2], CI), float.Parse(s[3], CI) });
            else if (s[0] == "vn") N.Add(new[] { float.Parse(s[1], CI), float.Parse(s[2], CI), float.Parse(s[3], CI) });
            else if (s[0] == "vt") T.Add(new[] { float.Parse(s[1], CI), float.Parse(s[2], CI) });
            else if (s[0] == "f") {
                var fi = new List<int>();
                for (int i = 1; i < s.Length; i++) {
                    var q = s[i].Split('/'); int a = Ix(q[0], P.Count), b = q.Length > 1 && q[1] != "" ? Ix(q[1], T.Count) : -1, c = q.Length > 2 && q[2] != "" ? Ix(q[2], N.Count) : -1;
                    string key = a + "/" + b + "/" + c; int id;
                    if (!map.TryGetValue(key, out id)) {
                        id = vs.Count; map[key] = id;
                        vs.Add(new[] { -P[a][0], P[a][1], P[a][2], c >= 0 ? -N[c][0] : 0, c >= 0 ? N[c][1] : 0, c >= 0 ? N[c][2] : 0, b >= 0 ? T[b][0] : 0, b >= 0 ? T[b][1] : 0, c >= 0 ? 1 : 0 });
                    }
                    fi.Add(id);
                }
                for (int i = 1; i + 1 < fi.Count; i++) { idx.Add(fi[0]); idx.Add(fi[i + 1]); idx.Add(fi[i]); }
            }
        }
        int n = vs.Count; if (n == 0 || idx.Count == 0) return "OBJ sem faces.";
        for (int i = 0; i + 2 < idx.Count; i += 3) {
            var A = vs[idx[i]]; var B = vs[idx[i + 1]]; var C = vs[idx[i + 2]];
            if (A[8] + B[8] + C[8] == 3) continue;
            float ux = B[0] - A[0], uy = B[1] - A[1], uz = B[2] - A[2], vx = C[0] - A[0], vy = C[1] - A[1], vz = C[2] - A[2];
            float nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx;
            foreach (var q in new[] { A, B, C }) if (q[8] == 0) { q[3] += nx; q[4] += ny; q[5] += nz; }
        }
        var fl = new float[n * 8]; float[] mn = { 1e30f, 1e30f, 1e30f }, mx = { -1e30f, -1e30f, -1e30f };
        for (int i = 0; i < n; i++) {
            var q = vs[i]; float l = (float)Math.Sqrt(q[3] * q[3] + q[4] * q[4] + q[5] * q[5]); if (l < 1e-9f) { q[4] = 1; l = 1; }
            fl[i * 8] = q[0]; fl[i * 8 + 1] = q[1]; fl[i * 8 + 2] = q[2]; fl[i * 8 + 3] = q[3] / l; fl[i * 8 + 4] = q[4] / l; fl[i * 8 + 5] = q[5] / l; fl[i * 8 + 6] = q[6]; fl[i * 8 + 7] = q[7];
            for (int k = 0; k < 3; k++) { mn[k] = Math.Min(mn[k], q[k]); mx[k] = Math.Max(mx[k], q[k]); }
        }
        var vb = new byte[n * 32]; Buffer.BlockCopy(fl, 0, vb, 0, vb.Length);
        var vd = m["m_VertexData"]; if (vd == null) return "Mesh sem m_VertexData (Unity antigo demais).";
        SetF(vd, "m_VertexCount", n);
        var chs = vd["m_Channels"].A.Kids;
        foreach (var c in chs) { SetF(c, "stream", 0); SetF(c, "offset", 0); SetF(c, "format", 0); SetF(c, "dimension", 0); }
        if (chs.Count > 1) { SetCh(chs[0], 0, 3); SetCh(chs[1], 12, 3); }
        int u = chs.Count > 6 ? 4 : 3; if (chs.Count > u) SetCh(chs[u], 24, 2);
        var td = vd.Kids.FirstOrDefault(k => k.N.Type == "TypelessData"); if (td == null) return "Layout de vértices não reconhecido."; td.Raw = vb;
        bool wide = n > 65535; var ib = new byte[idx.Count * (wide ? 4 : 2)];
        for (int i = 0; i < idx.Count; i++) { if (wide) Buffer.BlockCopy(BitConverter.GetBytes(idx[i]), 0, ib, i * 4, 4); else Buffer.BlockCopy(BitConverter.GetBytes((ushort)idx[i]), 0, ib, i * 2, 2); }
        m["m_IndexBuffer"].A.Raw = ib; SetF(m, "m_IndexFormat", wide ? 1 : 0); SetF(m, "m_Use16BitIndices", wide ? 0 : 1);
        var sa = m["m_SubMeshes"].A; var sm = V.Zero(sa.N.Kids[1]); sa.Kids = new List<V> { sm };
        SetF(sm, "firstByte", 0); SetF(sm, "indexCount", idx.Count); SetF(sm, "topology", 0); SetF(sm, "baseVertex", 0); SetF(sm, "firstVertex", 0); SetF(sm, "vertexCount", n);
        foreach (var bx in new[] { sm.Path("localAABB"), m["m_LocalAABB"] }) if (bx != null)
            for (int k = 0; k < 3; k++) { string a = "xyz"[k].ToString(); SetF(bx, "m_Center." + a, (mn[k] + mx[k]) / 2); SetF(bx, "m_Extent." + a, (mx[k] - mn[k]) / 2); }
        foreach (var nm in new[] { "m_BindPose", "m_BoneNameHashes", "m_Skin", "m_BlendShapeData", "m_CompressedMesh", "m_BonesAABB", "m_VariableBoneCountWeights", "m_StreamData" }) { var z = m[nm]; if (z != null) z.Reset(); }
        SetF(m, "m_MeshCompression", 0); SetF(m, "m_IsReadable", true); SetF(m, "m_KeepVertices", true); SetF(m, "m_KeepIndices", true);
        return "";
    }

    // ----- audio a partir de .wav (PCM16) -> FSB5 PCM -----
    static string AudioFromWav(V a, string file) {
        var w = File.ReadAllBytes(file); int ch = 0, fr = 0, bits = 0, tag = 0; byte[] pcm = null; int p = 12;
        while (p + 8 <= w.Length) {
            string id = Encoding.ASCII.GetString(w, p, 4); int sz = BitConverter.ToInt32(w, p + 4);
            if (id == "fmt ") { tag = BitConverter.ToUInt16(w, p + 8); ch = BitConverter.ToUInt16(w, p + 10); fr = BitConverter.ToInt32(w, p + 12); bits = BitConverter.ToUInt16(w, p + 22); }
            else if (id == "data") { pcm = new byte[Math.Min(sz, w.Length - p - 8)]; Array.Copy(w, p + 8, pcm, 0, pcm.Length); }
            p += 8 + sz + (sz & 1);
        }
        if (pcm == null || tag != 1 || bits != 16 || ch < 1 || ch > 2) return "Use WAV PCM 16-bit, mono ou estéreo.";
        int fi = Array.IndexOf(new[] { 0, 8000, 11000, 11025, 16000, 22050, 24000, 32000, 44100, 48000 }, fr);
        if (fi < 1) return "Frequência " + fr + " Hz sem suporte. Use 8000, 11025, 16000, 22050, 24000, 32000, 44100 ou 48000.";
        int ns = pcm.Length / (2 * ch); var ms = new MemoryStream(); var bw = new BinaryWriter(ms);
        bw.Write(Encoding.ASCII.GetBytes("FSB5")); bw.Write(1); bw.Write(1); bw.Write(8); bw.Write(0); bw.Write(pcm.Length); bw.Write(2); bw.Write(new byte[32]);
        bw.Write((ulong)(fi << 1) | (ulong)((ch - 1) << 5) | ((ulong)ns << 34)); bw.Write(pcm); bw.Flush();
        var fsb = ms.ToArray(); var res = a["m_Resource"];
        if (res != null && ((string)res["m_Source"].Val) != "") {
            var nd = ResNode((string)res["m_Source"].Val); if (nd == null) return "Arquivo .resS do áudio não encontrado no bundle.";
            int off = (nd.Data.Length + 15) / 16 * 16; var nb = new byte[off + fsb.Length]; Array.Copy(nd.Data, nb, nd.Data.Length); Array.Copy(fsb, 0, nb, off, fsb.Length); nd.Data = nb;
            SetF(res, "m_Offset", off); SetF(res, "m_Size", fsb.Length);
        } else if (a["m_AudioData"] != null) a["m_AudioData"].Raw = fsb;
        else return "Layout de AudioClip não suportado.";
        SetF(a, "m_Channels", ch); SetF(a, "m_Frequency", fr); SetF(a, "m_BitsPerSample", 16); SetF(a, "m_Length", (float)ns / fr); SetF(a, "m_CompressionFormat", 0);
        return "";
    }
}
