// a local method is not visible outside of its class (19.3, 8.18)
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
  covergroup cg @@(begin h.lm);
    coverpoint a;
  endgroup
endmodule
