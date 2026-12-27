module main;
  wire [7:0] b = 8'b10101100;
  wire [7:0] c = 8'b01010011;
  // 1800-2017 A.8.4: selects applied to concatenations
  p1: assert final ({b, c}[9:6] == 4'b0001);
  p2: assert final ({b, c}[8] == 0);
  p3: assert final ({b, c}[15-:4] == 4'b1010);
  p4: assert final ({2{b}}[11:4] == 8'b11001010);
endmodule
