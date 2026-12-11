module main;
  bit [7:0] a, b;
  bit [7:0] c = {<<{a, b}};
endmodule
