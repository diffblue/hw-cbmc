// Nonblocking assignments to bit-selects and part-selects.  The indices
// are evaluated when the assignment is executed, and the updates are done
// in the order of the assignments (1800-2017 10.4.2).
module top;
  reg [7:0] x = 0;
  integer i = 0;
  initial begin
    x[i] <= 1;
    i = 3;
    x[7:4] <= 4'b1010;
    x[5] <= 0;
    #1 $display("%b", x);
    x[3:0] <= x[7:4];
    x[7:4] <= x[3:0];
    #1 $display("%b", x);
  end
endmodule
