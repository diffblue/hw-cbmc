// break cannot be used in a fork to control a loop outside of it (12.8)
module m;
  initial forever begin
    fork
      break;
    join
  end
endmodule
