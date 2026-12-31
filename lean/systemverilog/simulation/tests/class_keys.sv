// Classes in packages and in units with parameter values: their keys are
// qualified by the scope of the declaration, and a specialization has its
// parameter values (8.25), which may name other specializations.
package p1;
class R #(type T=int, string N="x"); static function T create(); T t = new; return t; endfunction endclass
class L #(type T=int); typedef R#(L#(T), "L") type_id; T v; endclass
class S; L#(bit) x; function void f(); x = L#(bit)::type_id::create(); x.v = 1; endfunction endclass
endpackage
module t1; import p1::*; S s; initial begin s = new; s.f(); $display("%b", s.x.v); end endmodule
package p2;
virtual class B; int b = 2; endclass
class R #(type T=int, int N=1) extends B; T t; static function int f(); R#(T,N) r = new; return r.b + N; endfunction endclass
class S #(type T=int); static function int g(); return R#(T,5)::f(); endfunction endclass
class X; endclass
endpackage
module t2; import p2::*; initial $display("%0d", S#(X)::g()); endmodule
module m3 #(int W=4);
class C #(int N = 3); int v = N+W; static int s = W; endclass
class D; int q = W; class E; int z = 5; endclass E e; function new; e = new; endfunction endclass
C #(8) g8; C g3; D d;
initial begin g8 = new; g3 = new; d = new; $display("%m %0d %0d %0d %0d %0d", g8.v, g3.v, d.q, d.e.z, C#(8)::s); end endmodule
module t3; m3 a(); m3 #(7) b(); endmodule
module m4 #(int W=4);
interface class I; pure virtual function int f(); endclass
class C implements I; virtual function int f(); return W; endfunction endclass
for (genvar k = 0; k < 2; k++) begin : g class D; int v = k + W; endclass D d; initial begin #1 d = new; $display("%m %0d", d.v); end end
I i; C c;
initial begin c = new; $display("%0d", $cast(i, c)); $display("%m %0d", i.f()); end endmodule
module t4; m4 a(); m4 #(7) b(); endmodule
module class_keys; t1 a(); if (1) begin : g t2 b(); end t3 c(); t4 d(); endmodule
