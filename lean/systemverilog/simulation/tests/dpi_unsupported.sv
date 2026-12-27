// calls of DPI imported subroutines (35) are not simulated: svsim reports
// them as unsupported (exit 3)
module top;
  import "DPI-C" function int c_add(int a, int b);
  initial begin
    $display("start");
    $display("%0d", c_add(1, 2));
  end
endmodule
