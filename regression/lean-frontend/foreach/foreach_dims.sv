// foreach (12.7.3) over the dimensions of a multidimensional array: the
// first dimension varies slowest, each from its left to its right bound; a
// dimension without a loop variable is not iterated; break leaves the loop.
module main;
  int n, nb, nk;
  logic [47:0] ord;
  logic [3:0] u [2:1][0:1][3:1];
  always_comb begin
    n = 0;
    ord = 0;
    foreach (u[i, j, k]) begin
      ord = {ord[43:0], i[0], j[0], k[1:0]};
      n++;
    end
    nb = 0;
    foreach (u[i, , k]) nb++;
    nk = 0;
    foreach (u[i, j]) begin
      if (i == 1 && j == 1) break;
      nk++;
    end
  end

  p0: assert final (n == 12);
  p1: assert final (nb == 6);
  p2: assert final (nk == 3);
  p3: assert final (ord == 48'h321765ba9fed);
endmodule
