// A parameter without a type has the type of its final value as a logic
// vector (6.20.2), not the enum type: assigning it to an enum needs a cast.
typedef enum logic [2:0] { A, B, C } e_t;
module param_implicit_enum;
  parameter P = B;
  e_t v = P;
endmodule
