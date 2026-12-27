module m #(parameter type T = int);
  initial
    case (type(T))
      type(int): ;
      3: $stop;
    endcase
endmodule
