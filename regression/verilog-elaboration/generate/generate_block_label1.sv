// 1800-2017 A.4.2: a generate block may be named by a label before begin
module main;
  parameter P = 1;
  if (P == 1) g1 : begin
    wire [7:0] w = 1;
  end
  else g1 : begin
    wire [7:0] w = 2;
  end
  for (genvar i = 0; i < 2; i++) g2 : begin
    wire [7:0] v = i + 10;
  end : g2
  case (P)
    1: g3 : begin wire [7:0] u = 5; end
    default: g3 : begin wire [7:0] u = 6; end
  endcase
  p1: assert final (g1.w == 1);
  p2: assert final (g2[1].v == 11);
  p3: assert final (g3.u == 5);
endmodule
