module main;

  // genvars in expressions, also with a negative value
  for(genvar i = -1; i < 1; i = i + 1) begin : g
    localparam q = i + 1;
    wire signed [7:0] x = i;
    initial p0: assert (x == i);
    initial p1: assert (i[0] == x[0]);
    initial p2: assert (q - 1 == i);
    for(genvar j = 0; j < 1; j = j + 1) begin : h
      initial p3: assert (x + j == i);
    end
  end

endmodule
