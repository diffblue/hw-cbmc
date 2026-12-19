// 27.4, 27.5: generate constructs whose conditions are constant
// expressions (11.2.1: a constant select of a parameter) that the constant
// evaluator does not compute (a select of an associative array, 7.8,
// 7.9.11); they are checked as in the default mode, with both branches
// (Items.withoutSelect), also under a defparam (23.10.1).
module leaf #(parameter int A [int] = '{0:1, 1:2, default:0}, parameter int W = 4)
  (output logic [3:0] y, output logic [3:0] z [2]);
  if (A[1] == 2) begin : g
    assign y = 4'd1;
  end else begin : h
    assign y = 4'd2;
  end
  case (A[0])
    1: begin : c1 end
    default: begin : c2 end
  endcase
  for (genvar i = 0; i < A[1]; i++) begin : l
    assign z[i] = W[3:0];
  end
endmodule
module mid (output logic [3:0] y, output logic [3:0] z [2]);
  leaf v (y, z);
endmodule
module top (output logic [3:0] y, output logic [3:0] z [2]);
  mid u (y, z);
  defparam u.v.W = 5;
endmodule
