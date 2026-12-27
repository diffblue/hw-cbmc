// one defparam, in two instances of a unit, sets two values of a parameter
module sub; parameter int W = 1; endmodule
module ann #(parameter int K = 0);
  defparam t.u.W = K;
endmodule
module t;
  sub u ();
  ann #(1) a1 ();
  ann #(2) a2 ();
endmodule
