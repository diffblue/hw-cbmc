// The design of regression/verilog-rtl/static-functions/static_inst.sv,
// with a testbench that prints what static_inst.stim prints there.
// Each instance of a module has its own static variables of its
// subroutines (13.3.2): 'u1.cnt.cnt' and 'u2.cnt.cnt' count separately
// (u2 only while 'en' is 1).  The static variables of a subroutine of a
// package (26.2) exist once.
// Expected: u1 counts at every edge (x1 = 1, 2, 3), u2 only while en is 1
// (en = 0 at edge 1: x2 = 0, 1, 2); static_pkg::next.n counts once per
// edge (p = 1, 2, 3).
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

module static_inst_tb;
  logic clk, en;
  bit [3:0] x1, x2, p;
  static_inst dut(.clk, .en, .x1, .x2, .p);
  initial begin
    clk = 0;
    en = 0;
    #1 $display("x1=%b x2=%b p=%b", x1, x2, p);
    clk = 1;
    #1 $display("x1=%b x2=%b p=%b u1.cnt.cnt=%b u2.cnt.cnt=%b", x1, x2, p,
                dut.u1.cnt.cnt, dut.u2.cnt.cnt);
    clk = 0;
    en = 1;
    repeat (2) begin
      #1 clk = 1;
      #1 $display("x1=%b x2=%b p=%b u1.cnt.cnt=%b u2.cnt.cnt=%b", x1, x2, p,
                  dut.u1.cnt.cnt, dut.u2.cnt.cnt);
      clk = 0;
    end
  end
endmodule
