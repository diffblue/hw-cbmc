module sub(input [7:0] a);
  wire [7:0] s = a + 8'd1;

  if(1) begin : g
    wire [7:0] t = s;
  end
endmodule

module main;

  localparam L = 1;

  generate
    for(genvar i = 0; i < 2; i = i + 1) begin : outer
      wire [7:0] x = i;
      sub u(x);
    end
  endgenerate

  // The names are resolved in the enclosing scopes, and the indices are
  // constant expressions.
  generate
    for(genvar k = 0; k < 2; k = k + 1) begin : chk
      wire [7:0] y = 8'd7;
      if(1) begin : inner
        initial p1: assert (outer[k].u.s >= 8'd1);
        initial p2: assert (outer[1 - k].u.g.t >= 8'd1);
        initial p3: assert (outer[L].x == 8'd1 && y == 8'd7);
      end
    end
  endgenerate

  initial p4: assert (outer[L - 1].u.g.t == 8'd1);

endmodule
