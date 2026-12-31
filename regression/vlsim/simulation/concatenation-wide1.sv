module top;
  reg [69:0] v;
  reg [71:0] x;
  reg [7:0] r;
  integer b;
  reg [39:0] y;
  initial begin
    v = 70'h3fffffffffffffffff;
    x = {v, 2'b01};
    $display("x = %b", x);
    $display("x = %d", x);

    // a negative operand contributes its two's complement bits
    b = 0 - 1;
    r = 1;
    y = {r, b};
    $display("y = %d", y);
  end
endmodule
