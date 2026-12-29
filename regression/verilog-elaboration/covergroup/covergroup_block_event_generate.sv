// a block event does not name a generate block (19.3, 27.6)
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
  for (genvar i = 0; i < 2; i++) begin : g end
  covergroup cg @@(begin g);
    coverpoint a;
  endgroup
endmodule
