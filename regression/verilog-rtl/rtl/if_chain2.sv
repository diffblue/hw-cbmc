// As if_chain1.sv, but the value is copied to further variables, which
// yields several constraints that share it. It has to stay shared when the
// constraints are lowered: the solver compares equal copies of the value as
// trees, which takes time exponential in the number of if statements. The
// system function call is lowered in a separate pass.
module main(input clk, input en, input [31:0] x);
  reg [31:0] y, z, q, r;

  always @(*) begin
    y = en ? 0 : 'x;
    if(x[0]) y = y + $countones(x); else y = y ^ 0;
    if(x[1]) y = y + $countones(x); else y = y ^ 1;
    if(x[2]) y = y + $countones(x); else y = y ^ 2;
    if(x[3]) y = y + $countones(x); else y = y ^ 3;
    if(x[4]) y = y + $countones(x); else y = y ^ 4;
    if(x[5]) y = y + $countones(x); else y = y ^ 5;
    if(x[6]) y = y + $countones(x); else y = y ^ 6;
    if(x[7]) y = y + $countones(x); else y = y ^ 7;
    if(x[8]) y = y + $countones(x); else y = y ^ 8;
    if(x[9]) y = y + $countones(x); else y = y ^ 9;
    if(x[10]) y = y + $countones(x); else y = y ^ 10;
    if(x[11]) y = y + $countones(x); else y = y ^ 11;
    if(x[12]) y = y + $countones(x); else y = y ^ 12;
    if(x[13]) y = y + $countones(x); else y = y ^ 13;
    if(x[14]) y = y + $countones(x); else y = y ^ 14;
    if(x[15]) y = y + $countones(x); else y = y ^ 15;
    if(x[16]) y = y + $countones(x); else y = y ^ 16;
    if(x[17]) y = y + $countones(x); else y = y ^ 17;
    if(x[18]) y = y + $countones(x); else y = y ^ 18;
    if(x[19]) y = y + $countones(x); else y = y ^ 19;
    if(x[20]) y = y + $countones(x); else y = y ^ 20;
    if(x[21]) y = y + $countones(x); else y = y ^ 21;
    if(x[22]) y = y + $countones(x); else y = y ^ 22;
    if(x[23]) y = y + $countones(x); else y = y ^ 23;
    if(x[24]) y = y + $countones(x); else y = y ^ 24;
    if(x[25]) y = y + $countones(x); else y = y ^ 25;
    if(x[26]) y = y + $countones(x); else y = y ^ 26;
    if(x[27]) y = y + $countones(x); else y = y ^ 27;
    if(x[28]) y = y + $countones(x); else y = y ^ 28;
    if(x[29]) y = y + $countones(x); else y = y ^ 29;
    if(x[30]) y = y + $countones(x); else y = y ^ 30;
    if(x[31]) y = y + $countones(x); else y = y ^ 31;
    z = y;
  end

  always @(posedge clk) begin
    q <= z;
    r <= y;
  end

  p0: assert property (@(posedge clk) z === y);
  p1: assert property (@(posedge clk) ##1 q === r);
  // fails
  p2: assert property (@(posedge clk) en && x == 1 |-> z == 0);
endmodule
