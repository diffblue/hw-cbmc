// A class of the name of a covergroup of another module is not that
// covergroup (19.3, 3.13): the call of its static method is not skipped
// as a call of a method of a covergroup, so it is a synthesis error
// (classes are not synthesized).
module other(input logic clk);
  bit v;
  covergroup util @(posedge clk); coverpoint v; endgroup
endmodule

module err_cover_names(input logic clk, output int q);
  other o(clk);
  class util;
    static function void set(ref int x); x = 5; endfunction
  endclass
  always @(posedge clk) util::set(q);
endmodule
