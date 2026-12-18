// non-ANSI ports without a net type and a data type are nets (23.2.2.3),
// unless the body declares them as variables (23.2.2.1)
module nonansi_net_ports(p, q, r, t);
  input p;
  output q;
  output r;
  reg r;
  output [3:0] t;
  assign q = p;
  assign q = 1'b0;     // a net may have several continuous drivers
  assign t = {4{p}};
  always @(p) r = p;
endmodule
