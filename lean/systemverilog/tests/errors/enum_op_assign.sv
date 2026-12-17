module m;
  typedef enum {A, B, C} E;
  E v;
  initial begin
    v = A;
    v += 1;
  end
endmodule
