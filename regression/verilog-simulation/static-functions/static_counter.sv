// The designs of regression/verilog-rtl/static-functions/ebmc_result_var.sv
// and ebmc_static_local.sv, with x as an output and a testbench.  The
// result variable of a static function (13.4.1, 13.4.2) and a static local
// of a static function (6.21) keep their values between calls: cnt
// returns 1, 2, 3, ... across calls and clock cycles.
// Expected: two calls per edge, x is the second: x = 2, 4, 6 in both.
module result_var(input clk, output int x);
  function int cnt(); cnt++; endfunction
  initial x = 0;
  always @(posedge clk) begin void'(cnt()); x <= cnt(); end
endmodule

module static_local(input clk, output int x);
  function int cnt(); static int k; k++; return k; endfunction
  initial x = 0;
  always @(posedge clk) begin void'(cnt()); x <= cnt(); end
endmodule

module static_counter_tb;
  logic clk;
  int x1, x2;
  result_var u1(.clk, .x(x1));
  static_local u2(.clk, .x(x2));
  initial begin
    clk = 0;
    repeat (3) begin
      #1 clk = 1;
      #1 $display("x1=%0d x2=%0d", x1, x2);
      clk = 0;
    end
  end
endmodule
