// a block event does not name an instance (19.3)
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
  covergroup cg @@(begin u1);
    coverpoint a;
  endgroup
endmodule
