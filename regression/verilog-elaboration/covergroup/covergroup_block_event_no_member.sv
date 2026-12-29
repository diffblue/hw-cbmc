// the scope of a hierarchical name has the member (19.3)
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
  child u1();
  covergroup cg @@(end u1.nosuch);
    coverpoint a;
  endgroup
endmodule
