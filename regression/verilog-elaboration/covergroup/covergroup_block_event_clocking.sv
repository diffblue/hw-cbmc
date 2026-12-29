// a block event does not name a clocking block (19.3, 14.3)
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
  clocking cb @(posedge clk); endclocking
  covergroup cg @@(end cb);
    coverpoint a;
  endgroup
endmodule
