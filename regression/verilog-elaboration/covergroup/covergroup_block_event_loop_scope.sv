// a for loop that declares its loop variable is an implicit block
// (12.7.1), so that the named block of its body is not a name of the
// module (19.3)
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
  initial for (int i = 0; i < 2; i++) begin : body a = i; end
  covergroup cg @@(begin body);
    coverpoint a;
  endgroup
endmodule
