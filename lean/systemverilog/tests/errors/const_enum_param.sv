// Only a value of the enum type can be assigned to an enum parameter
// (6.19.3), also in a parameter override (23.10).
typedef enum logic [2:0] { A, B, C } e_t;
module const_enum_param_leaf #(parameter e_t P = A) ();
endmodule
module const_enum_param;
  const_enum_param_leaf #(.P(3'd2)) u();
endmodule
