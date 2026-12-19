// an error in a specialization two levels down: 'leaf' with N = 3 has no
// generate block 'g_two'
module leaf #(parameter int N = 2) ();
  if (N == 2) begin : g_two
    logic x;
  end
endmodule
module mid #(parameter int M = 2) ();
  leaf #(.N(M)) l ();
  wire y = l.g_two.x;
endmodule
module top;
  mid #(.M(3)) m ();
endmodule
