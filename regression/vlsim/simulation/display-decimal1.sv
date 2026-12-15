module top;
  integer x;
  reg [11:0] r;
  reg signed [7:0] s;
  reg b;
  initial begin
    x = 42;
    r = 10;
    s = 8'hfd;
    b = 1;
    $display("x = %d", x);
    $display(":%d: :%d: :%d:", r, s, b);
    $display(x);
  end
endmodule
