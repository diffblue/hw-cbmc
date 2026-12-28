// the target scope of a bind directive with a list of target instances
// is not found (23.11)
module chk; endmodule
module leaf; endmodule
module top;
  leaf u1();
  bind no_such_module : u1 chk c();
endmodule
