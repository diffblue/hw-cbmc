// the methods of a covergroup are built-in: they have no statements
// (19.3, 19.8)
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
  covergroup other; coverpoint a; endgroup
  other o = new;
  covergroup cg @@(begin o.sample);
    coverpoint a;
  endgroup
endmodule
