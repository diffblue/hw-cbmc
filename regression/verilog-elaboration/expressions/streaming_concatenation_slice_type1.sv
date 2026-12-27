module main;
  wire [31:0] a = 32'h41424344;
  typedef logic [15:0] half;
  always assert property ({<< byte {a}} == 32'h44434241);
  always assert property ({<< half {a}} == 32'h43444142);
  always assert property ({<< 8 {a}} == 32'h44434241);
endmodule
