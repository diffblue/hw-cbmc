module top;
  integer g, i, j;
  reg [7:0] r;
  reg signed [7:0] s;
  reg [99:0] w;
  initial begin
    i = 3;
    g = i << 2;
    $display("i << 2 = %d", g);
    $display("12 >> 1 = %d", 12 >> 1);
    i <<= 1;
    $display("i <<= 1: %d", i);
    i >>= 1;
    $display("i >>= 1: %d", i);
    i <<<= 2;
    $display("i <<<= 2: %d", i);

    // the result has the width of the left operand
    r = 8'b1000_0001;
    r = r << 1;
    $display("r << 1 = %d", r);
    r = 8'h80;
    g = r >> 7;
    $display("r >> 7 = %d", g);
    r = r >>> 1;
    $display("unsigned r >>> 1 = %d", r);
    r = r << 8;
    $display("r << 8 = %d", r);

    // arithmetic shifts of signed operands
    s = 0 - 16;
    s = s >>> 2;
    $display("s >>> 2 = %d", s);
    s = s >> 2;
    $display("s >> 2 = %d", s);
    j = 0 - 16;
    g = j >>> 2;
    $display("j >>> 2 = %d", g);
    g = j >> 28;
    $display("j >> 28 = %d", g);
    j >>>= 1;
    $display("j >>>= 1: %d", j);
    g = 1 <<< 4;
    $display("1 <<< 4 = %d", g);

    // wider than 64 bits
    w = 1;
    w = w << 90;
    w = w >> 89;
    $display("w = %d", w);
  end
endmodule
