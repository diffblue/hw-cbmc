module main;

  reg m [0:0][0:0];

  p0: assert property (m[0][0] == m[0][0]);

endmodule
