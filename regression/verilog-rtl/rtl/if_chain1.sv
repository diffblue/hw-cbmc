// A sequence of if statements, each of which updates the same variable
// in both branches. The value of the variable is linear in size as a
// DAG, but exponential as a tree; before, this design ran out of memory.
// The value is x when en is false, so that it is not named by an
// auxiliary wire.
module main(input clk, input en, input [31:0] x);
  reg [31:0] y;

  always @(*) begin
    y = en ? 0 : 'x;
    if(x[0]) y = y + 0; else y = y ^ 0;
    if(x[1]) y = y + 1; else y = y ^ 1;
    if(x[2]) y = y + 2; else y = y ^ 2;
    if(x[3]) y = y + 3; else y = y ^ 3;
    if(x[4]) y = y + 4; else y = y ^ 4;
    if(x[5]) y = y + 5; else y = y ^ 5;
    if(x[6]) y = y + 6; else y = y ^ 6;
    if(x[7]) y = y + 7; else y = y ^ 7;
    if(x[8]) y = y + 8; else y = y ^ 8;
    if(x[9]) y = y + 9; else y = y ^ 9;
    if(x[10]) y = y + 10; else y = y ^ 10;
    if(x[11]) y = y + 11; else y = y ^ 11;
    if(x[12]) y = y + 12; else y = y ^ 12;
    if(x[13]) y = y + 13; else y = y ^ 13;
    if(x[14]) y = y + 14; else y = y ^ 14;
    if(x[15]) y = y + 15; else y = y ^ 15;
    if(x[16]) y = y + 16; else y = y ^ 16;
    if(x[17]) y = y + 17; else y = y ^ 17;
    if(x[18]) y = y + 18; else y = y ^ 18;
    if(x[19]) y = y + 19; else y = y ^ 19;
    if(x[20]) y = y + 20; else y = y ^ 20;
    if(x[21]) y = y + 21; else y = y ^ 21;
    if(x[22]) y = y + 22; else y = y ^ 22;
    if(x[23]) y = y + 23; else y = y ^ 23;
    if(x[24]) y = y + 24; else y = y ^ 24;
    if(x[25]) y = y + 25; else y = y ^ 25;
    if(x[26]) y = y + 26; else y = y ^ 26;
    if(x[27]) y = y + 27; else y = y ^ 27;
    if(x[28]) y = y + 28; else y = y ^ 28;
    if(x[29]) y = y + 29; else y = y ^ 29;
    if(x[30]) y = y + 30; else y = y ^ 30;
    if(x[31]) y = y + 31; else y = y ^ 31;
    if(x[0]) y = y + 32; else y = y ^ 32;
    if(x[1]) y = y + 33; else y = y ^ 33;
    if(x[2]) y = y + 34; else y = y ^ 34;
    if(x[3]) y = y + 35; else y = y ^ 35;
    if(x[4]) y = y + 36; else y = y ^ 36;
    if(x[5]) y = y + 37; else y = y ^ 37;
    if(x[6]) y = y + 38; else y = y ^ 38;
    if(x[7]) y = y + 39; else y = y ^ 39;
    if(x[8]) y = y + 40; else y = y ^ 40;
    if(x[9]) y = y + 41; else y = y ^ 41;
    if(x[10]) y = y + 42; else y = y ^ 42;
    if(x[11]) y = y + 43; else y = y ^ 43;
    if(x[12]) y = y + 44; else y = y ^ 44;
    if(x[13]) y = y + 45; else y = y ^ 45;
    if(x[14]) y = y + 46; else y = y ^ 46;
    if(x[15]) y = y + 47; else y = y ^ 47;
    if(x[16]) y = y + 48; else y = y ^ 48;
    if(x[17]) y = y + 49; else y = y ^ 49;
    if(x[18]) y = y + 50; else y = y ^ 50;
    if(x[19]) y = y + 51; else y = y ^ 51;
    if(x[20]) y = y + 52; else y = y ^ 52;
    if(x[21]) y = y + 53; else y = y ^ 53;
    if(x[22]) y = y + 54; else y = y ^ 54;
    if(x[23]) y = y + 55; else y = y ^ 55;
    if(x[24]) y = y + 56; else y = y ^ 56;
    if(x[25]) y = y + 57; else y = y ^ 57;
    if(x[26]) y = y + 58; else y = y ^ 58;
    if(x[27]) y = y + 59; else y = y ^ 59;
    if(x[28]) y = y + 60; else y = y ^ 60;
    if(x[29]) y = y + 61; else y = y ^ 61;
    if(x[30]) y = y + 62; else y = y ^ 62;
    if(x[31]) y = y + 63; else y = y ^ 63;
  end

  // y + i and y ^ i agree on bit 0, and 32 of the constants are odd
  p0: assert property (@(posedge clk) en |-> y[0] == 0);
  p1: assert property (@(posedge clk) en && x == 0 |-> y == 0);
  p2: assert property (@(posedge clk) en && x == 32'hffffffff |-> y == 2016);
  p3: assert property (@(posedge clk) en && x == 32'h12345678 |-> y == 680);
  // fails
  p4: assert property (@(posedge clk) en && x == 32'h12345678 |-> y == 681);
endmodule
