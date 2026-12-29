// a class scope 'C::m' names a class (19.3, A.2.11)
package p; task pt; endtask endpackage
module child; endmodule
virtual class V; pure virtual function void pm(); endclass
module m;
  int a, q;
  logic clk;
  class C;
    int x;
    function void m; endfunction
    local function void lm; endfunction
  endclass
  covergroup cg @@(begin q::m);
    coverpoint a;
  endgroup
endmodule
