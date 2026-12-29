// the name of a bound instance clashes with a name of the target scope
// (23.11)
module chk; endmodule
module leaf;
  logic c;
endmodule
module top;
  leaf u();
endmodule

bind leaf chk c();
