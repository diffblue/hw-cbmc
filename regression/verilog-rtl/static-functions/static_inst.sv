// Each instance of a module has its own static variables of its
// subroutines (13.3.2): 'u1.cnt.cnt' and 'u2.cnt.cnt' count separately
// (u2 only while 'en' is 1).  The static variables of a subroutine of a
// package (26.2) exist once.
package static_pkg;
  function bit [3:0] next(); static bit [3:0] n; n++; return n; endfunction
endpackage
module static_ctr(input logic clk, en, output bit [3:0] x);
  function bit [3:0] cnt(); cnt++; endfunction
  always @(posedge clk) if (en) x <= cnt();
endmodule
module static_inst(input logic clk, en, output bit [3:0] x1, x2, p);
  static_ctr u1(.clk, .en(1'b1), .x(x1));
  static_ctr u2(.clk, .en, .x(x2));
  always @(posedge clk) p <= static_pkg::next();
endmodule
