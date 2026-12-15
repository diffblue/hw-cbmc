---- MODULE instance1 ----
EXTENDS Naturals
VARIABLE x
N == INSTANCE Other WITH a <- x, b <- 1
INSTANCE Third WITH c <- x + 1
D == x<-1
====
