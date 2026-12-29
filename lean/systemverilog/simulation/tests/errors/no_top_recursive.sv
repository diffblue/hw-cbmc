// Modules that instantiate each other: there is no top-level module (23.3.1).
module a;
  b u();
endmodule

module b;
  a u();
endmodule
