// always_comb cannot contain fork-join statements, also not join_none
// (9.2.2.2.2)
module m(input logic b, output logic a);
  always_comb begin
    a = b;
    fork
      $display("x");
    join_none
  end
endmodule
