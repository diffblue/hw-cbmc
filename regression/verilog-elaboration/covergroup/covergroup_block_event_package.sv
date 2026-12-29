// a block event names a task or function by its hierarchical name, not
// by a package scope (19.3, A.2.11)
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
  covergroup cg @@(end p::pt);
    coverpoint a;
  endgroup
endmodule
