module main(input clk);

  // A parameter of a packed array type in elaboration-time constant
  // expressions: the conditions of generate constructs, ranges, and
  // $bits and the array query functions (1800-2017 11.2.1, 27, 20.6.2,
  // 20.7).
  localparam logic [1:0][3:0] P = 8'h12;
  localparam logic [2:0][1:0][1:0] P3 = 12'h123;

  // conditional generate constructs, with an element and with the array
  if(P[1] == 4'h1) begin : g1
    wire [3:0] x = 4'd1;
  end else begin : g1
    wire [3:0] x = 4'd2;
  end

  if(P) begin : g2
    wire [3:0] x = 4'd1;
  end else begin : g2
    wire [3:0] x = 4'd2;
  end

  case(P[0])
    4'h1: begin : g3 wire [3:0] x = 4'd1; end
    4'h2: begin : g3 wire [3:0] x = 4'd2; end
    default: begin : g3 wire [3:0] x = 4'd3; end
  endcase

  // loop generate constructs
  wire [3:0] e [2];
  for(genvar i = 0; i < 2; i++) begin : l1
    assign e[i] = P[i];
  end

  wire [7:0] f;
  for(genvar i = 0; i < $size(P); i++) begin : l2
    if(P[i] == 4'h2) begin
      assign f[4*i +: 4] = 4'ha;
    end else begin
      assign f[4*i +: 4] = P[i];
    end
  end

  // ranges and sizes
  wire [P[0]:0] w1;
  wire [P:0] w2;
  wire [P3[0] - 1:P[1][0]] w3;
  reg [7:0] mem [P[0]];
  wire [P[1]:0][P[0]:0] w4;

  p1: assert final (g1.x == 4'd1 && g2.x == 4'd1 && g3.x == 4'd2);
  p2: assert final (e[0] == 4'h2 && e[1] == 4'h1 && f == 8'h1a);
  p3: assert final ($bits(w1) == 3 && $bits(w2) == 19 && $bits(w3) == 2);
  p4: assert final ($bits(mem) == 16 && $bits(w4) == 6);
  p5: assert final ($bits(P) == 8 && $bits(P[0]) == 4 && $bits(P3) == 12);
  p6: assert final ($bits(P3[0]) == 4 && $bits(P3[0][0]) == 2);
  p7: assert final ($size(P) == 2 && $left(P) == 1 && $right(P) == 0);
  p8: assert final ($high(P3) == 2 && $low(P3) == 0 && $size(P3) == 3);
  p9: assert final (g3.x == 4'd1);

endmodule
