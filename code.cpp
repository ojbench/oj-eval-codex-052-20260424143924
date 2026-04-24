#include <bits/stdc++.h>
using namespace std;

struct Term {
    int a; // coefficient
    int b, c, d; // exponents of x, sinx, cosx
};

struct Poly {
    vector<Term> t;

    static Poly zero() { return Poly(); }
    static Poly one() {
        Poly p; p.t.push_back({1,0,0,0}); return p;
    }

    void simplify() {
        // combine like terms and sort by (b desc, c desc, d desc)
        if (t.empty()) return;
        // accumulate by key
        map<tuple<int,int,int>, long long, greater<tuple<int,int,int>>> mp; // keep order by key desc
        for (auto &x: t) {
            if (x.a==0) continue;
            auto key = make_tuple(x.b, x.c, x.d);
            mp[key] += x.a;
        }
        t.clear();
        for (auto &kv: mp) {
            long long coeff = kv.second;
            if (coeff==0) continue;
            auto [bb,cc,dd] = kv.first;
            // guaranteed to fit in int per statement
            t.push_back({(int)coeff, bb, cc, dd});
        }
        // already in desired order due to greater comparator
    }

    bool is_zero() const { return t.empty(); }

    bool is_one() const {
        return t.size()==1 && t[0].a==1 && t[0].b==0 && t[0].c==0 && t[0].d==0;
    }

    Poly operator+(const Poly &o) const {
        Poly r; r.t.reserve(t.size()+o.t.size());
        r.t.insert(r.t.end(), t.begin(), t.end());
        r.t.insert(r.t.end(), o.t.begin(), o.t.end());
        r.simplify();
        return r;
    }
    Poly operator-(const Poly &o) const {
        Poly r; r.t.reserve(t.size()+o.t.size());
        r.t.insert(r.t.end(), t.begin(), t.end());
        for (auto x: o.t) { x.a = -x.a; r.t.push_back(x);} 
        r.simplify();
        return r;
    }
    Poly operator*(const Poly &o) const {
        if (t.empty() || o.t.empty()) return Poly();
        Poly r; r.t.reserve((size_t)t.size()*o.t.size());
        for (auto &x: t) {
            for (auto &y: o.t) {
                long long coeff = 1LL * x.a * y.a;
                Term z{(int)coeff, x.b + y.b, x.c + y.c, x.d + y.d};
                r.t.push_back(z);
            }
        }
        r.simplify();
        return r;
    }
    Poly derivate() const {
        Poly r;
        for (auto &x: t) {
            // derivative of a*x^b sin^c x cos^d x
            if (x.b >= 1) {
                Term y{x.a * x.b, x.b-1, x.c, x.d};
                r.t.push_back(y);
            }
            if (x.c >= 1) {
                // c * a * x^b sin^{c-1} x cos^{d+1} x
                long long coeff = 1LL * x.a * x.c;
                Term y{(int)coeff, x.b, x.c-1, x.d+1};
                r.t.push_back(y);
            }
            if (x.d >= 1) {
                // -d * a * x^b sin^{c+1} x cos^{d-1} x
                long long coeff = -1LL * x.a * x.d;
                Term y{(int)coeff, x.b, x.c+1, x.d-1};
                r.t.push_back(y);
            }
        }
        r.simplify();
        return r;
    }
    string to_string_poly() const {
        if (t.empty()) return string("0");
        string s;
        bool first = true;
        for (auto &x: t) {
            int a = x.a;
            int bb = x.b, cc = x.c, dd = x.d;
            bool is_const = (bb==0 && cc==0 && dd==0);
            if (first) {
                // first term: print sign only if negative
                if (a < 0) s.push_back('-');
            } else {
                s.push_back(a < 0 ? '-' : '+');
            }
            int aa = abs(a);
            bool printed_coeff = false;
            if (is_const) {
                s += std::to_string(aa);
                printed_coeff = true;
            } else {
                if (aa != 1) { s += std::to_string(aa); printed_coeff = true; }
                // if aa==1 and not const, omit coefficient entirely
            }
            auto append_x = [&](int exp){
                if (exp==0) return;
                s += "x";
                if (exp != 1) { s += '^'; s += std::to_string(exp); }
                printed_coeff = true;
            };
            auto append_trig = [&](const char* base, int exp){
                if (exp==0) return;
                if (exp==1) { s += string(base) + 'x'; }
                else { s += string(base) + '^' + std::to_string(exp) + 'x'; }
                printed_coeff = true;
            };
            append_x(bb);
            append_trig("sin", cc);
            append_trig("cos", dd);
            if (!printed_coeff && !is_const) {
                // This happens when aa==1 and exponents are zero? But then is_const would be true. So safe.
            }
            first = false;
        }
        return s;
    }
};

struct Frac {
    Poly p, q; // p/q
    Frac() {}
    Frac(const Poly &pp, const Poly &qq): p(pp), q(qq) {}
    static Frac from_int(int v) {
        Poly num; num.t.push_back({v,0,0,0});
        return Frac(num, Poly::one());
    }
    static Frac from_term(const Term &tm) {
        Poly num; num.t.push_back(tm);
        return Frac(num, Poly::one());
    }
    Frac operator+(const Frac &o) const {
        return Frac(p*o.q + q*o.p, q*o.q);
    }
    Frac operator-(const Frac &o) const {
        return Frac(p*o.q - q*o.p, q*o.q);
    }
    Frac operator*(const Frac &o) const {
        return Frac(p*o.p, q*o.q);
    }
    Frac operator/(const Frac &o) const {
        return Frac(p*o.q, q*o.p);
    }
    Frac derivate() const {
        // interpret as (f/g)' = (f' * g - g' * f) / (g * g)
        Frac f(p, Poly::one());
        Frac g(q, Poly::one());
        Frac fp( p.derivate(), Poly::one());
        Frac gp( q.derivate(), Poly::one());
        return (fp * g - gp * f) / (g * g);
    }
    string to_string_frac() const {
        Poly pn = p; pn.simplify();
        Poly qn = q; qn.simplify();
        if (pn.is_zero()) return string("0");
        if (qn.is_one()) return pn.to_string_poly();
        // parentheses if more than one term
        auto wrap = [](const Poly &poly)->string{
            if (poly.t.size()<=1) return poly.to_string_poly();
            string s = "("; s += poly.to_string_poly(); s += ")"; return s;
        };
        return wrap(pn) + "/" + wrap(qn);
    }
};

struct Parser {
    const string &s;
    int n; int i;
    Parser(const string &str): s(str), n((int)str.size()), i(0) {}

    // Utilities
    bool starts_with(int pos, const string &k) const {
        if (pos + (int)k.size() > n) return false;
        for (int j=0;j<(int)k.size();++j) if (s[pos+j]!=k[j]) return false;
        return true;
    }

    bool end() const { return i>=n; }

    // Grammar: E -> T ((+|-) T)*
    // T -> F ((*|/) F)*
    // F -> '(' E ')' | termtoken
    
    Frac parse() { return parseE(); }

    Frac parseE() {
        Frac left = parseT();
        while (!end()) {
            if (s[i]=='+') { ++i; Frac right = parseT(); left = left + right; }
            else if (s[i]=='-') { ++i; Frac right = parseT(); left = left - right; }
            else break;
        }
        return left;
    }
    Frac parseT() {
        Frac left = parseF();
        while (!end()) {
            if (s[i]=='*') { ++i; Frac right = parseF(); left = left * right; }
            else if (s[i]=='/') { ++i; Frac right = parseF(); left = left / right; }
            else break;
        }
        return left;
    }
    Frac parseF() {
        if (s[i]=='(') {
            ++i; Frac e = parseE();
            // s[i] should be ')'
            if (i<n && s[i]==')') ++i; // inputs valid
            return e;
        }
        // else parsetermtoken or integer constant
        Term tm{1,0,0,0};
        // optional leading sign handled at E level, except at expression start or after '('
        // but per input spec, a negative sign only appears at these positions, which we already handle in parseE as binary '-'. For leading '-', it appears before first token; But parseE won't see unary minus. So we need to handle unary leading '-' here when immediately encountered at factor start.
        int sign = 1;
        if (s[i]=='+' ) { ++i; }
        else if (s[i]=='-') { sign = -1; ++i; }

        // coefficient digits (optional)
        int coeff = 0; bool has_coeff = false;
        while (i<n && isdigit((unsigned char)s[i])) { has_coeff=true; coeff = coeff*10 + (s[i]-'0'); ++i; }
        if (has_coeff) tm.a = sign*coeff; else tm.a = sign; // if no coefficient, 1 or -1

        // parse sequence of variable groups possibly in any order: x(^exp)?, sinx(^exp)?, cosx(^exp)?
        // They are concatenated without '*' and end when next char indicates operator, end, or ')'
        auto read_exp = [&](int &exp_out){
            int val = 0; bool has=false; while (i<n && isdigit((unsigned char)s[i])) { has=true; val=val*10+(s[i]-'0'); ++i; }
            exp_out = has? val: 0;
        };
        bool progressed = true;
        while (i<n && progressed) {
            progressed = false;
            if (s[i]=='x') {
                ++i; int e=1; if (i<n && s[i]=='^'){ ++i; int tmp; read_exp(tmp); e = tmp; }
                tm.b += e; progressed=true; continue;
            }
            if (starts_with(i, "sinx")) {
                i += 4; int e=1; if (i<n && s[i]=='^'){ ++i; int tmp; read_exp(tmp); e = tmp; }
                tm.c += e; progressed=true; continue;
            }
            // support sin^kx form (no space): "sin^2x"
            if (starts_with(i, "sin") && i+3 < n && s[i+3]=='^') {
                i += 4; // skip "sin^"
                int e=1; int tmp; read_exp(tmp); e = tmp; 
                if (i<n && s[i]=='x') { ++i; }
                tm.c += e; progressed=true; continue;
            }
            if (starts_with(i, "cosx")) {
                i += 4; int e=1; if (i<n && s[i]=='^'){ ++i; int tmp; read_exp(tmp); e = tmp; }
                tm.d += e; progressed=true; continue;
            }
            // support cos^kx form: "cos^2x"
            if (starts_with(i, "cos") && i+3 < n && s[i+3]=='^') {
                i += 4; // skip "cos^"
                int e=1; int tmp; read_exp(tmp); e = tmp; 
                if (i<n && s[i]=='x') { ++i; }
                tm.d += e; progressed=true; continue;
            }
        }
        // If nothing parsed except possibly coefficient, it's a pure integer constant term
        return Frac::from_term(tm);
    }
};

int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    string str; if(!(cin>>str)) return 0;
    Parser ps(str);
    Frac f = ps.parse();
    string g = f.to_string_frac();
    Frac df = f.derivate();
    string h = df.to_string_frac();
    cout<<g<<"\n"<<h<<"\n";
    return 0;
}
