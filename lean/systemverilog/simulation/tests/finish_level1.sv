// With argument 1, which need not be constant, $finish prints the
// simulation time and the location (20.2, Table 20-2).  The exit code
// is 0.
module top;
  int level = 1;
  initial begin
    #7 $display("before $finish");
    $finish(level);
    $display("not reached");
  end
endmodule
