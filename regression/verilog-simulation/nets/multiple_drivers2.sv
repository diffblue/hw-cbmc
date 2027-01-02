// Drivers of different and of overlapping bits of a net, net declaration
// assignments, concatenations as targets, generate blocks, and the
// propagation through further continuous assignments.
module main;
  reg [3:0] a, b;
  reg en_a, en_b;

  // a bus with two drivers that are enabled one at a time (or not)
  wire [3:0] bus;
  assign bus = en_a ? a : 4'bzzzz;
  assign bus = en_b ? b : 4'bzzzz;
  wire [3:0] copy = bus;
  wire parity = ^bus;

  // overlapping ranges, in both directions
  wire [7:0] down;
  assign down[4:1] = a;
  assign down[6:3] = b;
  wire [0:7] up;
  assign up[1:4] = a;
  assign up[3:6] = b;

  // several nets
  wire c;
  wire [2:0] d;
  assign {c, d} = a;
  assign {d, c} = b;

  // a signed net, and a driver by declaration
  wire signed [3:0] s = a;
  assign s = a;

  // one driver per iteration
  wor [1:0] any;
  genvar i;
  generate
    for(i = 0; i < 4; i = i + 1) begin : gen
      wire bit_i;
      assign bit_i = a[i];
      assign any[i % 2] = bit_i;
    end
  endgenerate

  task show;
    $display("bus=%b copy=%h parity=%b down=%b up=%b c=%b d=%b s=%0d any=%b",
      bus, copy, parity, down, up, c, d, s, any);
  endtask

  initial begin
    a = 4'b1010; b = 4'b0110; en_a = 0; en_b = 0;
    #1 show;
    en_a = 1;
    #1 show;
    en_b = 1;
    #1 show;
    en_a = 0;
    #1 show;
    a = 4'b0000; b <= 4'b0000;
    #1 show;
    a = 4'b1111;
    #1 show;
  end
endmodule
