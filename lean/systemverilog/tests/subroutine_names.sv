// Subroutines and the names of their scopes (3.13): out-of-block methods
// (8.24), pure virtual methods (8.21), DPI imports and exports (35.5.4),
// modport imports (25.7), subroutines of the same name in other scopes
// (compilation unit, package, class, generate blocks), calls before the
// declaration, and named blocks with other names.
class C;
  extern function int f();
  extern task t();
endclass
class D;
  extern function int f();
endclass
function int C::f(); return 1; endfunction
task C::t(); endtask
function int D::f(); return 2; endfunction
virtual class V;
  pure virtual function void f();
endclass
class E extends V;
  function void f(); endfunction
endclass

function int f(); return 0; endfunction

package p;
  function int f(); return g(); endfunction
  function int g(); return 1; endfunction
  typedef int T;
  function T h(); return 0; endfunction
endpackage

interface bus;
  logic a;
  task t(); endtask
  function int f(); return 0; endfunction
  modport m(import t, import f, input a);
endinterface

module top;
  import p::h;
  bus u();
  export "DPI-C" function e;
  export "DPI-C" task et;
  function void e(); endfunction
  task et(); endtask
  import "DPI-C" function int imp(int x);
  typedef logic [3:0] T;
  initial $display(f(), h(), later());
  function T later(); return 1; endfunction
  function int f(); return 3; endfunction
  parameter P = 1;
  if (P) begin : g
    function int f(); return 1; endfunction
  end else begin : g
    function int f(); return 2; endfunction
  end
  for (genvar i = 0; i < 2; i++) begin : l
    function int f(); return i; endfunction
  end
  initial begin : b
    C c;
    c = new;
    $display(c.f(), g.f(), l[1].f());
  end
  always @(*) begin : named_always
  end
endmodule
