// Drive strengths of net declarations and continuous assignments, charge
// strengths of trireg nets (6.3.2, 10.3.4).
module top(input a, input b);
  wire (highz1, pull0) w = a & b;
  wire (weak0, strong1) w2;
  wire (supply1, weak0) w3;
  trireg (large) #(0, 0, 50) cap1;
  trireg (small) signed [3:0] cap2;
  trireg (medium) cap3;
  assign (pull1, supply0) #1 w2 = a | b;
  assign (strong0, highz1) w3 = a;
endmodule
