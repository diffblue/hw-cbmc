module main(input [7:0] a, b, output reg [7:0] y);

  reg [7:0] t;

  // the names that the auxiliary wires for t would get
  wire [7:0] t_aux = a;
  wire [7:0] t_aux$1 = b;

  // The value of t is read back, and is named by auxiliary wires.
  always_comb begin
    t = 0;
    for(int i = 0; i < 8; i++)
      if(b[i])
        t = t + a;
      else
        t = t - a;
    y = t;
  end

  p0: assert final (t_aux == a && t_aux$1 == b);
  p1: assert final (b == 8'hff -> y == 8'(8 * a));
  p2: assert final (b == 8'h00 -> y == 8'(0 - 8 * a));
  p3: assert final (b == 8'h0f -> y == 0);

endmodule
