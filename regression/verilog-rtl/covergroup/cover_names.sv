// The covergroups of synthesis are the covergroup types of the type
// checker, which are qualified by the scope of their declaration (19.3,
// 3.13): the package 'util' and the class 'util' of 'err_cover_names'
// are not the covergroup 'util' of the module 'other', so their calls are
// not skipped as calls of methods of a covergroup.
package util;
  function automatic void set(output int x); x = 5; endfunction
endpackage

module other(input logic clk);
  bit v;
  covergroup util @(posedge clk); coverpoint v; endgroup
endmodule

module cover_names(input logic clk, output int q);
  other o(clk);
  always_ff @(posedge clk) util::set(q);
endmodule
