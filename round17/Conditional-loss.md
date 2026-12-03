# A conditional test on exact interior strings

Let v run uniformly over the |D|^m possible strings of the chosen m=k/8+O(1) consecutive interior block positions in Interior-eighth.md. Write W_v for the endpoint law fixing this exact string and leaving all other blocks unrestricted; write A_v for the law fixing it and requiring every other block to lie in D. Normalize both laws to mass N per ending. Averaging in v gives the projected law W and the genuine law A, respectively. Put d_v=(J(W_v)-J(A_v))/N.

For all sufficiently large k there is the following alternative:

* the genuine prime log mass exceeds .01 N, or
* more than one in 5000 of the genuine interior strings v have d_v>.5.

For the perturbed phase, write d*_v=(J*(W_v)-J*(A_v))/N. More than one in 5000 strings exhibit d*_v>.5 at every sufficiently large length, unconditionally. The first alternative already supplies whole prime endpoints at the given length. If the second alternative fails on infinitely many k, H3 follows.

Proof. Uniformly in v one has |J(A_v)|/N, |J*(A_v)|/N <=350 eventually. To see this, condition additionally on all blocks above v. The bottom h=floor(.54k) contiguous blocks are genuine free alphabet slots. The digital divisor discrepancy on them is uniform in the height translation and ending, by the round-two proof via absolute character sums; its weighted level in terms of X exceeds X^.20 since .54 alpha/2>.20. Averaging these bounds with the cylinder masses does not degrade their relative error. The dimension-one upper sieve at cutoff X^.095 has s=.20/.095<3 and gives total logarithmic rough mass at most (10/.20+o(1))N, uniformly. On these rows |g|<=6 eventually by the denominator and ten-factor bound. The same bounds, or better ones, hold for W_v, since its entire lower digit interval is unrestricted.

If P_A<=.01N, the exact sign identity and G(A)/N>=C-o(1) give J(A)/N <= (.03-C)/2+o(1). The flat certificate gives lim J(B)/N> -1.107. Thus the mean over v of e_v=(J(B)-J(A_v))/N exceeds .580 eventually; e_v<=350. On all but o(1) of v, the per-string bound in Interior-eighth.md gives |J(W_v)-J(B)|/N<.001. If at most one in 5000 v had d_v>.5 then the mean of e_v would be at most .501+350/5000+o(1)<.580. The same proof for f* uses the stronger unconditional bound limsup J*(A)/N < -1.702 and the identical flat limit. These alternatives cover actual individual lengths, not just a mixture. They quantify how often imposing the remaining digit restrictions must lower this particular signed observable if there are few actual primes. We have not bounded that loss from above for the ordinary phase on the fully certified words.
