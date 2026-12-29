module main;

  // Assignments to selects in constant functions use the declared range
  // (1800-2017 7.4.1, 11.5.1).
  function automatic logic [7:0] offset();
    logic [11:4] v;
    v = 8'h0f;
    v[11] = 1;
    v[4] = 0;
    v[7:6] = 2'b01;
    offset = v;
  endfunction

  function automatic logic [7:0] negative();
    logic [3:-4] v;
    int i;
    v = 0;
    for(i = -4; i < 3; i = i + 3)
      v[i] = 1;
    negative = v;
  endfunction

  function automatic logic [7:0] ascending();
    logic [2:9] v;
    v = 8'h0f;
    v[2] = 1;
    v[4:5] = 2'b10;
    v[6 +: 2] = 2'b01;
    v[9 -: 2] = 2'b10;
    ascending = v;
  endfunction

  // Bits outside of the variable are not affected (1800-2017 11.5.1).
  function automatic logic [7:0] out_of_range();
    logic [7:0] v;
    int i;
    v = 0;
    i = 8;
    v[i] = 1;
    i = -1;
    v[i] = 1;
    v[i +: 3] = 3'b011;
    i = 6;
    v[i +: 4] = 4'b1101;
    i = 40;
    v[i -: 4] = 4'b1111;
    out_of_range = v;
  endfunction

  // The variable stays signed.
  function automatic int sign();
    logic signed [7:0] v;
    v = 0;
    v[7] = 1;
    sign = v;
  endfunction

  // Blocking assignments take effect in the given order.
  function automatic logic [3:0] order();
    logic [3:0] v;
    v = 4'b0001;
    v[1] = v[0];
    v[0] = 0;
    v[2] = v[1] & !v[0];
    v[3:2] ^= 2'b10;
    order = v;
  endfunction

  // Concatenations (1800-2017 11.4.12)
  function automatic logic [8:0] concatenation();
    logic signed [3:0] a;
    logic [3:0] b;
    logic c;
    a = 0;
    {c, a[2:1], b} = 7'b1_10_0110;
    concatenation = {c, a, b};
  endfunction

  p0: assert final (offset() == 8'b1000_0110);
  p1: assert final (negative() == 8'b0100_1001);
  p2: assert final (ascending() == 8'b1010_0110);
  p3: assert final (out_of_range() == 8'b0100_0001);
  p4: assert final (sign() == -128);
  p5: assert final (order() == 4'b1110);
  p6: assert final (concatenation() == 9'b1_0100_0110);

  localparam P0 = offset();
  localparam P1 = negative();
  localparam P2 = ascending();
  localparam P3 = out_of_range();
  localparam P4 = sign();
  localparam P5 = order();
  localparam P6 = concatenation();

  c0: assert final (P0 == 8'b1000_0110);
  c1: assert final (P1 == 8'b0100_1001);
  c2: assert final (P2 == 8'b1010_0110);
  c3: assert final (P3 == 8'b0100_0001);
  c4: assert final (P4 == -128);
  c5: assert final (P5 == 4'b1110);
  c6: assert final (P6 == 9'b1_0100_0110);

  // out-of-range indices do not wrap around
  r0: assert final (P3[7]);

endmodule
