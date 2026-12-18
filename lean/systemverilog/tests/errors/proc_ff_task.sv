// a task called from always_ff shall not block (9.2.2.4)
module m(input logic clk, d, output logic q);
  task t;
    @(negedge clk) q <= d;
  endtask
  always_ff @(posedge clk) t();
endmodule
