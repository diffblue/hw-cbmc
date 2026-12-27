// System tasks and functions of Clauses 20 and 21 (signatures only).
module top;
  parameter P = $;
  integer seed, r, fd;
  typedef enum {a, b} e_t;
  e_t e;
  bit [7:0] mem [4];
  initial begin
    r = $dist_uniform(seed, 0, 10);
    r = $dist_normal(seed, 5, 2) + $dist_erlang(seed, 2, 3) + $dist_exponential(seed, 4);
    r = $dist_poisson(seed, 3) + $dist_chi_square(seed, 2) + $dist_t(seed, 2);
    if ($isunbounded(P)) r = 1;
    r = $cast(e, 1);
    $cast(e, 0);
    fd = $fopen("f.txt", "w");
    $fdisplayb(fd, 1); $fdisplayh(fd, 1); $fdisplayo(fd, 1);
    $fwriteb(fd, 1); $fwriteh(fd, 1); $fwriteo(fd, 1);
    $fstrobe(fd, 1); $fmonitor(fd, r);
    $monitorb(r); $strobeh(r);
    $fflush(fd); $fflush;
    r = $ftell(fd) + $fseek(fd, 0, 0) + $rewind(fd) + $ungetc(65, fd) + $fread(mem, fd);
    $dumplimit(100); $dumpflush; $dumpports(top, "p.vcd");
    $assertcontrol(3); $assertpassoff; $assertfailon;
    $q_initialize(1, 1, 5, r); $q_add(1, 1, 1, r); $q_exam(1, 1, r, r);
    r = $q_full(1, r);
    r = $coverage_control(1, 2, 3, top) + $coverage_get_max(1, 2, top);
  end
endmodule
