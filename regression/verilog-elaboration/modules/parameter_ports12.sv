module sub #(parameter int N = 123)();
endmodule

module main;
  sub #(.N(int)) s();
endmodule
