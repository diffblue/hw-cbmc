// Out-of-block method and constraint declarations (8.24, 18.5.1),
// `endfunction : new`, class scopes of specializations `C#(...)::`
// (8.25.1), pure constraints (18.5.2).
typedef real T;

class C;
  typedef int T;
  int v;
  extern function T f();
  extern function real f2();
  extern virtual protected task t(int arg, int d = 3);
  extern function new(int x);
  extern constraint c1;
  constraint c2;
  constraint c3 { v > 0; }
  extern static function int s();
endclass

function C::T C::f();
  return v;
endfunction

function real C::f2();
  return 1.0;
endfunction

task C::t(int arg, int d);
  v = arg + d;
endtask

function C::new(int x);
  v = x;
endfunction : new

function int C::s();
  return 7;
endfunction

constraint C::c1 { v < 10; }

class P #(int a = 25, type E = int);
  parameter int b = 23;
  E e;
  static function int get();
    return P::b + a;
  endfunction
endclass

virtual class A;
  pure constraint pc;
endclass

class A2 extends A;
  constraint pc { 1; }
endclass

package pkg;
  class K;
    extern function int g();
  endclass
  function int K::g();
    return 2;
  endfunction
endpackage

module top;
  C c;
  P #(15) p;
  int x;
  initial begin
    c = new(3);
    x = c.f() + C::s();
    x = P#()::b + P#(3)::b + P#(.a(4))::b + P#(1, byte)::get();
    p = P#(15)::new;
  end
endmodule
