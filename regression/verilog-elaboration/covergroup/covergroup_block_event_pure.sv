// a pure virtual method has no statements (19.3, 8.21)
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
  covergroup cg @@(end V::pm);
    coverpoint a;
  endgroup
endmodule
