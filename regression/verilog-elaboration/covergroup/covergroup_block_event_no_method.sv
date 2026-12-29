// the class of a handle has the method (19.3)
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
  C h;
  covergroup cg @@(end h.nosuch);
    coverpoint a;
  endgroup
endmodule
