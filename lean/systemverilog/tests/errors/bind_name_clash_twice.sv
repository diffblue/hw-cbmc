// a bind directive in a unit with two instances binds into its target
// scope twice (23.11: "The latter situation will occur if a design
// contains more than one instance of a module containing a bind
// statement")
module chk; endmodule
module leaf; endmodule
module aux;
  bind leaf chk c();
endmodule
module top;
  leaf u();
  aux a1();
  aux a2();
endmodule
